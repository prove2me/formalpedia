-- Prove2me | Theorems.hex_25.hex_54.Thm_GlobalTheory_LocalOpsW_comm_off
-- name    : GlobalTheory.LocalOpsW.comm_off
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:39:45.301316+00:00
-- url     : https://prove2.me/theorems/25549a25-8f3b-53c9-b073-7e5201fb9437
-- title:
--   Local Ops W: comm off
-- statement:
--   The Local Ops W construction uses the comm off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActsExists.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ActsExists.lean#L19-L50

import Mathlib
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_78.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsExists
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d2.hex_e1.Thm_GlobalTheory_ThK_LocalOps_comm_off
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.Published
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open scoped Matrix
open GlobalTheory GlobalTheory.LocalOpsW

theorem GlobalTheory.LocalOpsW.comm_off {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E}
    {om : Rep σ X W} (hWeil : M.IsWeil ψ χX χW om) (v : Pl F) (x : UA σ X.J × UA σ W.J)
    (hx1 : x.1 ∈ UAt σ X (evFin F v)) (hx2 : x.2 ∈ UAt σ W (evFin F v))
    (u : AF F) (hu : evFin F v u = 0) (p q : Fin n × Fin d → AF F) (Φ : (Fin n × Fin d → AF F) → ℂ)
    (hΦ : Φ ∈ GlobalTheory.WeilM.schA F (Fin n × Fin d)) :
    om x (GlobalTheory.WeilM.schr ψ (u • p, u • q) Φ) = GlobalTheory.WeilM.schr ψ (u • p, u • q) (om x Φ) := by sorry
