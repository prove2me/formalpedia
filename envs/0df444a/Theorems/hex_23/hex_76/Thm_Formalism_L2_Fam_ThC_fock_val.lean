-- Prove2me | Theorems.hex_23.hex_76.Thm_Formalism_L2_Fam_ThC_fock_val
-- name    : Formalism.L2.Fam.ThC.fock_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:02:23.592178+00:00
-- url     : https://prove2.me/theorems/2376c531-5716-56e4-9180-f22157c5a2ac
-- title:
--   Th C: fock val
-- statement:
--   The Th C construction uses the fock val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L261-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/ThetaCJ.lean#L261-L269

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_16.hex_8a.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCJ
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
variable {D : D7}
variable {V W : HSp D}

theorem Formalism.L2.Fam.ThC.fock_val (s : GA D V) (t : GA D W) (τ : D.what₂.Tau) (x : WA V W) : valTau (th0 D) τ (sympl V W (fockJ s t x) x) =
    -(2 * (tauE D τ D.host.xi0).im * (cmpAt D τ (hHom V W x (actHom V W s t x))).re) := by sorry
