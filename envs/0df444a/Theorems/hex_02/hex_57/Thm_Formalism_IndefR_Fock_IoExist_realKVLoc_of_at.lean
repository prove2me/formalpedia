-- Prove2me | Theorems.hex_02.hex_57.Thm_Formalism_IndefR_Fock_IoExist_realKVLoc_of_at
-- name    : Formalism.IndefR.Fock.IoExist.realKVLoc_of_at
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:14.301302+00:00
-- url     : https://prove2.me/theorems/0257129c-b5e1-5a6e-a627-40495a87b6c2
-- title:
--   Io Exist: real KVLoc of at
-- statement:
--   The Io Exist construction uses the real KVLoc of at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L983-L990
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L983-L990

import Definitions.hex_bc.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_RealKVCompatU
import Definitions.hex_1f.hex_45.Def_Formalism_LocalToGlobal_IndefiniteReal_FockModel2
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_3f.hex_c4.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IoExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.IndefR.Links
  Formalism.IndefR.WeilFull Formalism.IndefR.Fock.Exist Matrix
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.IoExist
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {V W : HSp D} {S' : D.what₂.Tau → SPar}

theorem Formalism.IndefR.Fock.IoExist.realKVLoc_of_at (M : DSModel W S') (p : D.what₂.Tau → ℕ) (nV : ℕ) (αV : D.what₂.Tau → ℚ)
    (ap am : D.what₂.Tau → ℕ → ℕ)
    (h : ∀ τ, (∀ i, M.ε τ i = decide ((i : ℕ) < p τ)) ∧
      KVWeightAt W.rank (p τ) nV (αV τ) (ap τ) (am τ) (Formalism.QuantumDeterminants.lowK (M.ε τ) (M.lam τ))) :
    RealKVLoc W M p nV αV := by sorry
