-- Prove2me | Theorems.hex_1f.hex_0e.Thm_GlobalTheory_ConeDom_finite_parts_of_compact
-- name    : GlobalTheory.ConeDom.finite_parts_of_compact
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:27:01.833174+00:00
-- url     : https://prove2.me/theorems/1f0e98a6-61a2-543c-801a-54d52f349309
-- title:
--   Cone Dom: finite parts of compact
-- statement:
--   The Cone Dom construction uses the finite parts of compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationTriplePeriodCaseAFourth.lean#L85-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EvaluationTriplePeriodCaseAFourth.lean#L85-L111

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOfMemSchA
import Definitions.hex_35.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaReal
import Definitions.hex_09.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaFinite
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_9b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralIdeleMajorantFinite
import Definitions.hex_ae.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationTriplePeriodCaseAFourth
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeDom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ConeDom.finite_parts_of_compact {B : Base F E} {b a' : ℕ} {G : Geo σ (b + 2) a'} {G₁ : Geo σ b a'}
    {H : Plane E (b + 2) b} {H' : Plane E (b + 2 + a') (b + a')} (hC : CfgA B G G₁ H H')
    {e : Fn F (b + 2) (b + 2 + a') →ₗ[ℂ] Fn F b (b + a')} (he : IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e)
    {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W} (hT : IsTriple B G X om om')
    {Ψ : Fn F (b + 2) (b + 2 + a')} (hΨ : Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')))
    {C : Set (UA σ G.V.J)} (hCc : IsCompact C) :
    ∃ (m : ℕ) (c : Fin m → Fin b × Fin (b + a') → Af F) (φ : Fin m → (Fin b × Fin (b + a') → Af F) → ℂ),
      (∀ j, φ j ∈ SB _) ∧ ∀ k ∈ C, ∀ (l : (AE F E)ˣ) (x : Fin b × Fin (b + a') → AF F),
        e (G.M.co.rho B.ψ (shiftA H H' l) (om (k, 1) Ψ)) x =
          ∑ j, e (G.M.co.rho B.ψ (shiftA H H' l) (om (k, 1) Ψ)) (fun q => ((x q).1, c j q)) * φ j (fun q => (x q).2) := by sorry
