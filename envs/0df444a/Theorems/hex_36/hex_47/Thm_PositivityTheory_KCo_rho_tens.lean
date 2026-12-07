-- Prove2me | Theorems.hex_36.hex_47.Thm_PositivityTheory_KCo_rho_tens
-- name    : PositivityTheory.KCo.rho_tens
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T13:29:01.906752+00:00
-- url     : https://prove2.me/theorems/36472edb-c678-598f-9e18-0dc370513a89
-- title:
--   KCo: rho tens
-- statement:
--   The KCo construction uses the rho tens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/CompFinLiftE.lean#L196-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/LocallyConstantCoinvariants/CompFinLiftE.lean#L196-L204

import Definitions.hex_4d.hex_b9.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_IndicatorMem
import Definitions.hex_cf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharLocalComponentNeOne
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_75.hex_fc.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_CompFinLiftE
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open Filter Topology NumberField IsDedekindDomain Matrix GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  GlobalTheory.CompanionTheory.Ar.RT.Move GlobalTheory.LatVac
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {n d : ℕ}
variable {X : Spc F E n} {W : Spc F E d} (M : Model σ X W)

theorem PositivityTheory.KCo.rho_tens (ψ : AddChar (AF F) ℂ) {u : Matrix (Fin n) (Fin d) (AE F E)} (hu : At (evFin F v) u) (φ)
    {r : (Fin n × Fin d → AF F) → ℂ} (hr : ∀ x z, At (evFin F v) z → r (x + z) = r x) :
    M.co.rho ψ u (tens (evFin F v) φ r) = tens (evFin F v) (locRho M ψ v u φ) r := by sorry
