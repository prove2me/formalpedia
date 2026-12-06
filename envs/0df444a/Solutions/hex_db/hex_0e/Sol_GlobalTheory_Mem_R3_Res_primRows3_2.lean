-- Prove2me | solution 2 for GlobalTheory.Mem.R3.Res.primRows3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:42.002387+00:00
-- url     : https://prove2.me/submissions/3e8c61b7-9093-4ad7-ac5c-94d9f4f17822

import Mathlib
import Definitions.hex_34.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FieldValuesMemFixedField
import Definitions.hex_22.hex_d6.Def_Formalism_LocalToGlobal_Divisibility_ColumnFamilyPlaceCharacterComap
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_42.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRangeFamily
import Definitions.hex_a9.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OrZeroOf
import Definitions.hex_49.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RestrictedCharacterDataValid
import Definitions.hex_41.hex_1d.Def_Formalism_LocalToGlobal_IndefiniteReal_PackageFromPrimitiveStatements
import Definitions.hex_ab.hex_5e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_VolumeLeOfTrivialFirstPair
import Theorems.hex_8e.hex_c6.Thm_GlobalTheory_Mem_R3_Res_pHecke
import Theorems.hex_81.hex_23.Thm_GlobalTheory_Mem_R3_Res_liftOnto
import Theorems.hex_c3.hex_df.Thm_GlobalTheory_Mem_R3_Res_pLevW
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c4.hex_99.Thm_GlobalTheory_Mem_R3_Res_pThmB
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Res
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T T' : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {f : T' → T} {μ : T'} {R : RealDat3 D (A3.comap id (f μ)) Ks} (mu : HeightOneSpectrum (𝓞 D.what₂.LL) → T')
  (tw : Finset (HeightOneSpectrum (𝓞 D.what₂.LL))) {P0 : Subgroup G} {ψ0 : P0 →* D.what₂.LLˣ} {P1 : Subgroup G} {ψ1 : P1 →* D.what₂.LLˣ}
set_option maxHeartbeats 4000000
namespace GlobalTheory.Mem.R3.Res
theorem _root_.solution {s : ℕ} (hok : (A3.comap id (f μ)).fam3.Ok3 s) (hs : (A3.comap id (f μ)).fam3.TypesSep3)
    (hC : R.WeakCharacterisation (bare3 _ P0 ψ0 P1 ψ1)) (h : PrimRows3 R (bare3 _ P0 ψ0 P1 ψ1)) :
    PrimRows3 (dat3 f μ R mu tw) (bare3 _ P0 ψ0 P1 ψ1) where
  heckeR t := h.heckeR (f t)
  heckeL j t := h.heckeL j (f t)
  hecke := pHecke mu tw h.hecke
  gUnit := h.gUnit
  gEquiv := ⟨fun t => h.gEquiv.1 (f t), fun j t => h.gEquiv.2 j (f t)⟩
  block := ⟨fun t => h.block.1 (f t), fun j t => h.block.2 j (f t)⟩
  rowTest := by
    obtain ⟨N, ψ, h1, h2⟩ := h.rowTest
    exact ⟨N, ψ, h1, fun t => h2 (f t)⟩
  liftTest j := by
    obtain ⟨N, ψ, h1, h2⟩ := h.liftTest j
    exact ⟨N, ψ, h1, fun t => h2 (f t)⟩
  liftTestB j := by
    obtain ⟨N, ψ, h1, h2, h3⟩ := h.liftTestB j
    exact ⟨N, ψ, h1, fun t => h2 (f t), h3⟩
  liftOnto := liftOnto mu tw h.hecke h.liftOnto
  pos b := by
    cases b
    · exact h.pos false
    · exact h.pos true
  posScal := ⟨h.posScal.1, fun i t => h.posScal.2 i (f t)⟩
  levE := h.levE
  h2P := ⟨h.h2P.1, fun t => h.h2P.2 (f t)⟩
  thmB := pThmB mu tw h.thmB
  sumE := h.sumE
  unif := h.unif
  mLat := h.mLat
  levW := pLevW mu tw hok hs hC h
  thmA i t := h.thmA i (f t)
  sumW := h.sumW
  scalConj := h.scalConj
  dimParts := h.dimParts
end GlobalTheory.Mem.R3.Res
