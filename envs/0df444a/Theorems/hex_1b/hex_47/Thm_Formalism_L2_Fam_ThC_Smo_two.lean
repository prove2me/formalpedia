-- Prove2me | Theorems.hex_1b.hex_47.Thm_Formalism_L2_Fam_ThC_Smo_two
-- name    : Formalism.L2.Fam.ThC.Smo.two
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:44.524511+00:00
-- url     : https://prove2.me/theorems/1b47a34b-9780-54a8-894a-26b4278f5321
-- title:
--   Smo: two
-- statement:
--   The Smo construction uses the two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCS.lean#L23-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCS.lean#L23-L41

import Definitions.hex_b0.hex_65.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCI
import Definitions.hex_3d.hex_7b.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCS
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (θ : InfF D) (V : HSp D)
variable {θ V}

theorem Formalism.L2.Fam.ThC.Smo.two {φ : GA D V → ℂ} (h : Smo θ V φ) (k : ℕ) (τs : Fin k → D.what₂.Tau)
    (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ) (hX : ∀ i, Xs i ∈ lieAt V (τs i)) (τ : D.what₂.Tau)
    (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hτ : X ∈ lieAt V τ) (g : GA D V) :
    ContDiff ℝ ∞ fun p : (Fin k → ℝ) × ℝ =>
      φ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (p.1 i)).prod * oneP θ V τ X p.2) := by sorry
