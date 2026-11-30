-- Prove2me | Theorems.hex_00.hex_be.Thm_GlobalTheory_Mem_Col2_dtQ_main
-- name    : GlobalTheory.Mem.Col2.dtQ_main
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:50:34.574038+00:00
-- url     : https://prove2.me/theorems/00beb55d-bb6e-53ab-9c4a-0945319dadf5
-- title:
--   Col2: dt Q main
-- statement:
--   The Col2 construction uses the dt Q main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90USurjective.lean#L341-L371
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/H90USurjective.lean#L341-L371

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_27.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TildeCharacterOnUnitary
import Definitions.hex_b0.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelativeLatticeDeterminantClassLawsStatement
import Definitions.hex_68.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90RangeEqNormOneOfIsQuad
import Definitions.hex_42.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_H90USurjective
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2

theorem GlobalTheory.Mem.Col2.dtQ_main :
    (∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) (e : Fin R.m → R.Psi → ℚ)
      (C : HFrame H e), ∃ X : DtPack H, X.Dt = DtQ H SQ ∧ HEq X.instDt (inferInstance : CommGroup (DtQ H SQ)) ∧
        HEq X.muTil (muTilQ H SQ C.mu0) ∧ HEq X.chiD (tildeQ H SQ C.chiPsi) ∧ HEq X.UO (UOQ H SQ) ∧
        HEq X.e1Dt (e1Q H SQ) ∧
        HEq X.relDet (letI := H.cmStar; fun N (L L' : SDLat H.E N) => relDetQ H SQ N L.1 L'.1)) ∧
    (∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) (σ : H.E →ₐ[H.F] H.E),
      (∀ x, σ x = H.conj x) → ∀ ι : Formalism.L2.DIV.AfE H.F H.E ≃+* FiniteAdeleRing (𝓞 H.E) H.E,
      (∀ x : H.E, ι (x ⊗ₜ[H.F] 1) = algebraMap H.E _ x) →
      (∀ z, z ∈ Formalism.L2.DIV.RInt H.F H.E ↔ ∀ Q : HeightOneSpectrum (𝓞 H.E), Valued.v (ι z Q) ≤ 1) →
      ∃ f : Formalism.L2.DIV.U1 σ →* DtQ H SQ, Function.Surjective f ∧
        ∀ (x : (Formalism.L2.DIV.AfE H.F H.E)ˣ) (h : Formalism.L2.DIV.h90 σ x ∈ Formalism.L2.DIV.U1 σ) (a : Ideles H.E),
          (a : AdeleRing (𝓞 H.E) H.E).2 = ι (x : Formalism.L2.DIV.AfE H.F H.E) → f ⟨_, h⟩ = QuotientGroup.mk a) ∧
    (∀ (D : D7) (C : CharFrame D) (SQ : Finset (HeightOneSpectrum (𝓞 D.host.E))) (ε : DtQ D.host SQ ≃* D.Dt),
      (∀ j, (D.muTil j).comp ε.toMonoidHom = muTilQ D.host SQ C.mu0 j) →
      D.chiD.comp ε.toMonoidHom = tildeQ D.host SQ C.chiPsi → D.UO = (UOQ D.host SQ).map ε.toMonoidHom →
      (∀ z, D.e1Dt z = ε (e1Q D.host SQ z)) →
      ∃ T : DtTied D C, ∀ a, T.eDt a = ε (QuotientGroup.mk a)) ∧
    (∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) (χ : HChar H.E),
      χ.TrivOn H.F → (∀ v, χ.TameAt v) → (∀ v, (∀ k, ¬ OverP H (H.g k) v) → ¬ AtQ H SQ v → χ.UnrAt v) →
      KDq H SQ ≤ (χ.1.comp (finPartI H.E)).ker ∧
        ∀ a, tildeQ H SQ χ (QuotientGroup.mk a) = χ.1 (finPartI H.E a)) ∧
    (∀ (R : Ranks) (H : Formalism.BasicNotions.Host R) (SQ : Finset (HeightOneSpectrum (𝓞 H.E))) (e : Fin R.m → R.Psi → ℚ)
      (C : HFrame H e) (x : DtQ H SQ),
      (∀ j, ‖((muTilQ H SQ C.mu0 j x : ℂˣ) : ℂ)‖ = 1) ∧ ‖((tildeQ H SQ C.chiPsi x : ℂˣ) : ℂ)‖ = 1) := by sorry
