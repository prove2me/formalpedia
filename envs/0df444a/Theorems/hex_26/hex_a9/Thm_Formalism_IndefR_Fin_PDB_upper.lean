-- Prove2me | Theorems.hex_26.hex_a9.Thm_Formalism_IndefR_Fin_PDB_upper
-- name    : Formalism.IndefR.Fin.PDB.upper
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:57:08.410601+00:00
-- url     : https://prove2.me/theorems/26a921ec-1bc9-5223-88f0-48d62d0059b1
-- title:
--   PDB: upper
-- statement:
--   The PDB construction uses the upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L463-L503
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L463-L503

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
set_option maxHeartbeats 800000

theorem Formalism.IndefR.Fin.PDB.upper (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) :
    ∃ c : ℕ, 0 < c ∧ ∀ t ∈ latAll S T ΛS ΛT, ∀ i j, IntF ((c • t) i j) := by sorry
