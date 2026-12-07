-- Prove2me | solution 1 for GlobalTheory.ThK.locOp_of_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:59:58.712014+00:00
-- url     : https://prove2.me/submissions/bcbc68ea-6614-4e1d-a26c-f4af7ed9f326

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_f3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActsRhoOfAtInf
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {κ : Type} [Fintype κ]
namespace GlobalTheory.ThK
theorem _root_.solution {v : Pl F} {T : ((κ → AF F) → ℂ) → ((κ → AF F) → ℂ)} (hT : ∀ Φ ∈ schA F κ, T Φ = Φ) {φ : (κ → Fv F v) → ℂ}
    (hφ : φ ∈ SB (κ → Fv F v)) : locOp v T φ = φ := locOp_eq hφ hφ fun _ hr => hT _ hr.2
end GlobalTheory.ThK
