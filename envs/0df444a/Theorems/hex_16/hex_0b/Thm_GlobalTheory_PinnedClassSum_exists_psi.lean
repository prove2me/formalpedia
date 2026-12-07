-- Prove2me | Theorems.hex_16.hex_0b.Thm_GlobalTheory_PinnedClassSum_exists_psi
-- name    : GlobalTheory.PinnedClassSum.exists_psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:02:03.44754+00:00
-- url     : https://prove2.me/theorems/160bf948-bff7-58be-bbc7-7ec35e00c98d
-- title:
--   Pinned Class Sum: exists psi
-- statement:
--   The Pinned Class Sum construction uses the exists psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDataLevelForms.lean#L129-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/OmegaDataLevelForms.lean#L129-L188

import Mathlib
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DatEqOfPhiHat
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_3f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastPosWtAOfPins
import Definitions.hex_59.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapTopLastPosRun
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_d7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfForallAlgHom
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
import Definitions.hex_00.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmulEntry
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitCOfCXiAt
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_a2.hex_b8.Thm_GlobalTheory_FamIntAt_exists_psi
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinnedClassSum
open GlobalTheory.GeoLevel GlobalTheory.Member Formalism.L2.Host
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000

theorem GlobalTheory.PinnedClassSum.exists_psi (V : HSp D) {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ} (d : DeltaDat Xo c n)
    (io : Dw.La →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E)) (hι : LatEmb V io) (hrk : Dw.p + Dw.q = V.rank)
    (hpq : 1 ≤ Dw.p + Dw.q) (hd : d.IsLev) (Q : Finset (Pl D.host.E)) (hQ : ∀ P ∈ Q, d.I ≤ P.asIdeal)
    (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ) (hmem : ∀ P ∈ Q, ∀ x, ((ch P x : ℂˣ) : ℂ) ∈ c.F) :
    ∃ ψ : (LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) →* c.Fˣ, ∀ (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d)
      (s : Dw.La →ₗ[𝓞 D.host.E] Dw.La) (u : GA D V) (U : Formalism.L2.Herm.intAf D.host.F D.host.E),
      (∀ a, (Submodule.Quotient.mk (s a) : LaI Xo c d) = k (Submodule.Quotient.mk a)) →
      (∀ a ∈ Mfr d.l₂ • (⊤ : Submodule (𝓞 D.host.E) Dw.La), ∃ w ∈ latGHat V 1,
        (finHom V u).1.mulVec (finVec V (io a)) - finVec V (io (s a)) = d.l₂.M • w) →
      unswap D U = (finHom V u).1.det → ∀ v : ∀ P : Q, (kP P.1)ˣ, (∀ P : Q, (v P : kP P.1) = resS D.host.F P.1 U) →
      (((ψ k : c.Fˣ) : c.F) : ℂ) = ∏ P : Q, ((ch P.1 (v P) : ℂˣ) : ℂ) := by sorry
