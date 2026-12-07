-- Prove2me | Theorems.hex_15.hex_a4.Thm_GlobalTheory_ArchComm_weil_rho_comm
-- name    : GlobalTheory.ArchComm.weil_rho_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:48:02.230099+00:00
-- url     : https://prove2.me/theorems/15a401c2-8f0b-53f3-84ce-de189f0ba1db
-- title:
--   Arch Comm: weil rho comm
-- statement:
--   The Arch Comm construction uses the weil rho comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SoTypeStableArchimedean.lean#L61-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SoTypeStableArchimedean.lean#L61-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzPreservingOperatorLocalStructureStatement
import Definitions.hex_cb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoTypeStableArchimedean
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ArchComm
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d : ℕ} {X : Spc F E n} {W : Spc F E d}

theorem GlobalTheory.ArchComm.weil_rho_comm {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {χX χW : Chr F E} {om : Rep σ X W}
    (hW : M.IsWeil ψ χX χW om) {g : UA σ X.J} {h : UA σ W.J} (hg : g ∈ UAt σ X (evI F)) (hh : h ∈ UAt σ W (evI F))
    (v : Pl F) (w : Matrix (Fin n) (Fin d) (AE F E)) (hw : At (evFin F v) w) (Φ : (Fin n × Fin d → AF F) → ℂ)
    (hΦ : Φ ∈ schA F (Fin n × Fin d)) : om (g, h) (M.co.rho ψ w Φ) = M.co.rho ψ w (om (g, h) Φ) := by sorry
