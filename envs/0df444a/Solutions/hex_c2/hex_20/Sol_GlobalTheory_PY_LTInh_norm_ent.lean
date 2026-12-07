-- Prove2me | solution 1 for GlobalTheory.PY.LTInh.norm_ent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:04:35.99949+00:00
-- url     : https://prove2.me/submissions/b5674332-aa25-4d55-942b-f975413bc9fe

import Mathlib
import Definitions.hex_fe.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_LTCrys
import Definitions.hex_d0.hex_e6.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ConradLocalTied
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLubinTateChar
import Definitions.hex_8b.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalArtinExistsHolds
import Definitions.hex_1b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlobalArtinReciprocityHolds
import Definitions.hex_93.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousExtensionAdicCompletion
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormEmbeddingIntegerLeOne
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_dd.hex_7c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__ConclusionFinite_37c661364ca0e793
import Definitions.hex_83.hex_f7.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_FinExtIsClosed
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ExistsNotInduces
import Theorems.hex_ff.hex_5b.Thm_GlobalTheory_PY_LTInh_ent_mul
import Theorems.hex_a9.hex_3e.Thm_GlobalTheory_PY_LTInh_ent_one
import Theorems.hex_e2.hex_bb.Thm_GlobalTheory_PY_LTInh_norm_ent_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne TensorProduct CompanionTheory.PRW.ACWD
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.PY GlobalTheory.PY.LTInh
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.PY.LTInh
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] {LL : FinExt l}
    (ψ : G →* GL (Fin 1) ↥LL.1) (hc : Continuous (ent ψ)) (g : G) : ‖ent ψ g‖ = 1 := by
  have h1 := norm_ent_le ψ hc g
  have h2 := norm_ent_le ψ hc g⁻¹
  have h3 : ‖ent ψ g‖ * ‖ent ψ g⁻¹‖ = 1 := by rw [← norm_mul, ← ent_mul, mul_inv_cancel, ent_one, norm_one]
  nlinarith [norm_nonneg (ent ψ g), norm_nonneg (ent ψ g⁻¹)]
end GlobalTheory.PY.LTInh
