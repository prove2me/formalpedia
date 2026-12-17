-- Prove2me | Theorems.hex_21.hex_01.Thm_GlobalTheory_Mem_Col2_AdT_DeepElt_core
-- name    : GlobalTheory.Mem.Col2.AdT.DeepElt.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T08:19:39.640512+00:00
-- url     : https://prove2.me/theorems/21011cf3-1e6f-5a11-9f2f-13b33a30bcd9
-- title:
--   Deep Elt: core
-- statement:
--   The Deep Elt construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DeepElementConjRationalAtBadPrime.lean#L155-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DeepElementConjRationalAtBadPrime.lean#L155-L285

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_30.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NumberFieldGLDenseInCompletionGLTwoSidedStatement
import Definitions.hex_2c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryAdelicSupportedAtBadPrimePlaceStatement
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismCongruentNearFrameReading
import Definitions.hex_53.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismsNearSameAdelicCongruent
import Definitions.hex_42.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFramesCongruentOneOfSameBadPlaceComponents
import Definitions.hex_de.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DeepElementConjRationalAtBadPrime
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_5e.hex_63.Thm_Formalism_LatticeBaseChangeAlt_LatticeIndexBis_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_b5.hex_3e.Thm_GlobalTheory_FrameAgree_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_c3.hex_e4.Thm_GlobalTheory_Mem_Col2_AdT_NearCong_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.DeepElt
open WithZero
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.Mem.Col2.AdT.DeepElt.core (P : HeightOneSpectrum (𝓞 E)) (hq : Valued.v ((qOf P : ℕ) : P.adicCompletion E) = exp (-1 : ℤ))
    (hiff : ∀ (N : ℕ) (z : GL (Fin n) (AfE F E)), GlobalTheory.TwU.CongAt P N z ↔
      ∀ r s, Valued.v (adAt F P (z.1 r s) - (1 : Matrix (Fin n) (Fin n) (P.adicCompletion E)) r s) ≤ exp (-(N : ℤ)))
    (G : (Sp E n ≃ₗ[E] Sp E n) →* GL (Fin n) E)
    (hG : ∀ h r s, (G h : Matrix (Fin n) (Fin n) E) r s = LinearMap.toMatrix' h.toLinearMap r s)
    (U : Subgroup (GL (Fin n) (AfE F E))) (Off : GL (Fin n) (AfE F E) → Prop)
    (hlift : ∀ A : GL (Fin n) (P.adicCompletion E), ∃ z ∈ U, Off z ∧ ∀ r s, adAt F P (z.1 r s) = A.1 r s)
    (D : ℕ) (hD : 1 ≤ D) (kk : GL (Fin n) (AfE F E)) (f : GL (Fin n) E)
    (h1 : GlobalTheory.TwU.CongAt P D (kk⁻¹ * GlobalTheory.TwU.ratA F f)) (h2 : GlobalTheory.TwU.CongAt P D ((GlobalTheory.TwU.ratA F f)⁻¹ * kk))
    (κ : GL (Fin n) (AfE F E)) (g : Sp E n ≃ₗ[E] Sp E n) (hg : g ∈ Formalism.L2.Col.GLint E n P)
    (h3 : GlobalTheory.TwU.CongAt P D (((GlobalTheory.TwU.ratA F f)⁻¹ * κ * GlobalTheory.TwU.ratA F f)⁻¹ * GlobalTheory.TwU.ratA F (G g)))
    (x : GL (Fin n) (AfE F E)) (hx : GlobalTheory.FrameAgree.locM P x = GlobalTheory.FrameAgree.locM P κ) (N : ℕ) :
    ∃ z ∈ U, Off z ∧ GlobalTheory.TwU.CongAt P N z ∧ ∃ g' ∈ Formalism.L2.Col.GLint E n P, CongE P D g g' ∧
      ∀ r s, adAt F P ((kk⁻¹ * (x * z) * kk).1 r s) = algebraMap E (P.adicCompletion E) ((G g').1 r s) := by sorry
