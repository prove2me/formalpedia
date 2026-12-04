-- Prove2me | Theorems.hex_40.hex_d8.Thm_Formalism_L2_Fam_ThC_tri_diag
-- name    : Formalism.L2.Fam.ThC.tri_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:30:58.951265+00:00
-- url     : https://prove2.me/theorems/40d8479e-b635-53ab-abe9-a0c64c14343f
-- title:
--   Th C: tri diag
-- statement:
--   The Th C construction uses the tri diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCN.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCN.lean#L35-L42

import Definitions.hex_9d.hex_9f.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCG
import Definitions.hex_18.hex_13.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCR
import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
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
variable {R : Type} [CommRing R] {ρ : ℕ}

theorem Formalism.L2.Fam.ThC.tri_diag {T W : Matrix (Fin ρ) (Fin ρ) R} (h : ∀ j i, i < j → T j i = 0) (h' : ∀ j i, i < j → W j i = 0) (i : Fin ρ) :
    (T * W) i i = T i i * W i i := by sorry
