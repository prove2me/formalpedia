-- Prove2me | Theorems.hex_06.hex_a2.Thm_GlobalTheory_CuspAllEmb_mul_detU_mem
-- name    : GlobalTheory.CuspAllEmb.mul_detU_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:16:41.222389+00:00
-- url     : https://prove2.me/theorems/06a24e93-ca5a-567b-b738-5e6fab8fc376
-- title:
--   Cusp All Emb: mul det U mem
-- statement:
--   The Cusp All Emb construction uses the mul det U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCuspFormsAllEmbeddingsOfInclusionReading.lean#L373-L384
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MemCuspFormsAllEmbeddingsOfInclusionReading.lean#L373-L384

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_37.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BddGood
import Definitions.hex_23.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemCuspOfVanishOn
import Definitions.hex_88.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldedIsSecZeroKeySection
import Definitions.hex_8b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsIntegralDetSubOne
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_42.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspSectionsLeSpanAlgebraicCuspForms
import Definitions.hex_e5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RdIndepOfLawsM
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_6a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemCuspFormsAllEmbeddingsOfInclusionReading
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspAllEmb
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}

theorem GlobalTheory.CuspAllEmb.mul_detU_mem (hf : 1 < Module.finrank ℚ E / 2) {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (m : ℤ)
    (hdet : ∀ k, ∀ γ ∈ (U.X k).Γ, (γ : Matrix (Fin r) (Fin r) E).det ^ m = 1) {la la' : ∀ k, Wt (U.X k).Ψ r}
    (e : ∀ k, la' k = la k + fun _ _ => m) (h : ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (la k) γ = 1)
    (h' : ∀ k, ∀ γ ∈ (U.X k).Γ, (U.X k).χ (la' k) γ = 1) {P : FDSec U.X} (hP : P ∈ holSub0 U.X la) :
    P * detU U m ∈ holSub0 U.X la' := by sorry
