-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ReadsTop.mem_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:34:41.866505+00:00
-- url     : https://prove2.me/submissions/8bffeb56-84a3-4927-bef0-48f659977bdd

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_2f.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_TiedTwSymAll
import Definitions.hex_a8.hex_44.Def_Formalism_LocalToGlobal_HermitianForms_ExtraSym
import Definitions.hex_06.hex_6e.Def_Formalism_LocalToGlobal_KernelLattices_AdaptedEnt
import Definitions.hex_36.hex_62.Def_Formalism_LocalToGlobal_KernelLattices_KerMtPin
import Definitions.hex_24.hex_4c.Def_Formalism_LocalToGlobal_KernelLattices_KerMemPin
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Chr Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (Z : Later B (I.cols l))
set_option maxHeartbeats 800000
namespace GlobalTheory.Mem.Col2.TC
namespace ReadsTop
theorem _root_.solution {u : B.Word} {a : I.ι} {Ch : Type} {chOf : (I.stp u a B.R.m).Cl → Ch}
    {Lb : Ch → Submodule (𝓞 B.host.E) (Fin (B.R.N B.R.m) → B.host.E)} {U : Ch → Subgroup (GA B (B.R.N B.R.m))} {chi : ∀ β, U β →* ℂˣ}
    {y : (I.stp u a B.R.m).Cl → GA B (B.R.N B.R.m)} {st : ∀ c, (I.stp u a B.R.m).Stab c → GL (Fin (B.R.N B.R.m)) B.host.E}
    (h : I.ReadsTop l Z u a chOf Lb U chi y st) (c : (I.stp u a B.R.m).Cl) (d : XPt (B.primes X) B.R I.sel (I.tup a))
    (g' : GA B (B.R.N B.R.m - 1)) (g : GA B (B.R.N B.R.m)) (hc : ((I.stp u a B.R.m).rep c).1.1 = tilF I.sel (I.tup a) u d) (hd : PtOf g' d)
    (hg : IsExt (I.rec7 l Z) (z0 X u) (inclE (F := (I.rec7 l Z).host.F) (FiniteAdeleRing (𝓞 (I.rec7 l Z).host.F) (I.rec7 l Z).host.F)) g'.1 g.1) :
    ∃ hm : g⁻¹ * y c ∈ U (chOf c), chi (chOf c) ⟨_, hm⟩ = 1 := by
  obtain ⟨k, hR, hk⟩ := h
  have h1 : (I.stp u a B.R.m).act c.1 1 ((I.stp u a B.R.m).rep c) = (I.stp u a B.R.m).rep c :=
    @one_smul _ _ _ ((I.stp u a B.R.m).actD c.1) _
  have e : y c * ((y c)⁻¹ * g) * k (chOf c) = g * k (chOf c) := by group
  have hq : PtOf (y c * ((y c)⁻¹ * g) * k (chOf c)) ((I.stp u a B.R.m).act c.1 1 ((I.stp u a B.R.m).rep c)).1.1 := by
    rw [e, h1, hc]
    exact hk _ d g' g hd hg
  have hx : (y c)⁻¹ * g ∈ U (chOf c) := (hR.lev c _ _ hq).2 ⟨1, map_one _, rfl, by rw [h1]⟩
  have hχ := hR.chr c ⟨_, hx⟩ 1 (map_one _) hq
  rw [map_one, Units.val_one, map_one] at hχ
  have e2 : g⁻¹ * y c = ((y c)⁻¹ * g)⁻¹ := by group
  refine ⟨e2 ▸ inv_mem hx, ?_⟩
  have e3 : (⟨g⁻¹ * y c, e2 ▸ inv_mem hx⟩ : U (chOf c)) = (⟨_, hx⟩ : U (chOf c))⁻¹ := Subtype.ext e2
  rw [e3, map_inv, inv_eq_one]
  exact Units.ext hχ
end ReadsTop
end GlobalTheory.Mem.Col2.TC
