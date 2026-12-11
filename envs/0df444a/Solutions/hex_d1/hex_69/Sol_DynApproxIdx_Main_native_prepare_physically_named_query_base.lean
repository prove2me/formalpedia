-- Prove2me | solution 1 for DynApproxIdx.Main.native_prepare_physically_named_query_base
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:58:20.012823+00:00
-- url     : https://prove2.me/submissions/21962b0a-7d87-4e58-99c2-0a5cd097e6e8

import Definitions.hex_58.hex_48.Def_DynApproxIdx_Main_NativePrepareQueryBase
import Theorems.hex_48.hex_89.Thm_DynApproxIdx_Main_native_read_and_intern_query_letters
import Theorems.hex_65.hex_b2.Thm_DynApproxIdx_Main_native_build_transient_query_base_tree

open DynApproxIdx.Main DynApproxIdx.Main.NativePrepareQueryBase DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items finalRadix)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge)
open DynApproxIdx.Main.NativeReplacementTree (wordsPerRow ticksPerRow)
open DynApproxIdx.Main.NativeBuildQueryBase (tree)
open DynApproxIdx.Main.SignatureArena (optionPlaced encode)
open DynApproxIdx.Main.OrderedNameTable (count Table)
open DynApproxIdx.Main.NumericParsePass (pack)

private theorem widened (B : ℕ) (P : List ℕ) : B ≤ finalRadix B P := by
  induction P generalizing B with
  | nil => exact le_rfl
  | cons x P ih => exact (le_max_left B (x+1)).trans (ih _)

private theorem pointerFits {R B top : ℕ} {u : NatState} {r : ℕ} {t : Table}
    (fit : top < R) (shape : optionPlaced B R top u r t) : u.mem r < R := by
  cases t with
  | none => change u.mem r=0 at shape;omega
  | some x =>
    change SignatureArena.placed B R top u.mem (u.mem r) (encode x) at shape
    unfold SignatureArena.placed at shape
    have := shape.2.1
    omega

theorem solution : NativePrepareQueryBase.Spec := by
  constructor
  · intro R a q B top p frame bits P tail t L s ready
    obtain ⟨floor,reserve,regions,qFit⟩:=ready.ingress.region
    obtain ⟨past,extra,bitFit⟩:=ready.bands
    obtain ⟨frameAt,header⟩:=ready.frameAt
    have enough := ready.source
    unfold reserved at enough
    obtain ⟨c,words,u,cb,wb,code,alloc,desc,radix,keptFrame,physical,_,raw,named,ui,uo,heapU⟩:=
      native_read_and_intern_query_letters.1 R a q B top p P tail t s ready.ingress
    have newLimit : top+words+wordsPerRow P.length*P.length ≤ a := by omega
    have oldRadix : 3 ≤ B := ready.ingress.radix.1
    have bigger := widened B P
    have bitPlane (j : ℕ) (valid : j < count t+P.length) : u.mem (bits+j)=0 :=
      (heapU _ (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))).trans (ready.zeroBits j valid)
    have frameWords : wordsAt u.mem frame [q,bits] := by
      intro j h
      rw [heapU _ (by omega) (.inr (by omega)) (.inr (by omega)) (.inr (by omega))]
      exact header j h
    have readyBuild : NativeBuildQueryBase.Input R (finalRadix B P) (top+words) a q frame bits (u.mem 50) t L P u :=
      ⟨⟨by omega,newLimit,regions,past,by omega⟩,⟨by omega,bitFit,extra⟩,⟨by omega,ready.ingress.radix.2.1,ready.countFit⟩,
        ⟨alloc,keptFrame.trans frameAt,rfl,desc⟩,frameWords,physical,pointerFits (by omega) physical,ready.names,
        bitPlane,raw,named NativeBuildQueryBase.unitWidth⟩
    obtain ⟨dCost,dWords,d,L',db,dw,build,cursor,frameNow,_,root,dict,sound,extension,model,spelling,size,rawNow,di,doo,heapD⟩:=
      native_build_transient_query_base_tree.1 R (finalRadix B P) (top+words) a q frame bits (u.mem 50) t L P u readyBuild
    let final:=top+words+dWords
    refine ⟨c+dCost,final,d,L',by unfold work;omega,by dsimp [final,reserved];omega,.seq code build,cursor,frameNow,
      root,dict,sound,extension,model,spelling,size,rawNow,di.trans ui,doo.trans uo,?_⟩
    intro j low safe outside inputArea descriptorArea
    change j < top ∨ top+words+dWords ≤ j at outside
    exact (heapD _ low safe (by omega)).trans (heapU _ low (by omega) inputArea descriptorArea)
  · exact ⟨native_read_and_intern_query_letters.2,native_build_transient_query_base_tree.2⟩
