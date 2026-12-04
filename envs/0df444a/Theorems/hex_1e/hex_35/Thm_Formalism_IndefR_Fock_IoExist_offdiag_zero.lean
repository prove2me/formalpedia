-- Prove2me | Theorems.hex_1e.hex_35.Thm_Formalism_IndefR_Fock_IoExist_offdiag_zero
-- name    : Formalism.IndefR.Fock.IoExist.offdiag_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:44:15.756703+00:00
-- url     : https://prove2.me/theorems/1e357979-6ed9-5e99-9a0e-60e047f62372
-- title:
--   Io Exist: offdiag zero
-- statement:
--   The Io Exist construction uses the offdiag zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L197-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L197-L207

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
variable {m n : ℕ}

theorem Formalism.IndefR.Fock.IoExist.offdiag_zero (p : D.what₂.Tau → ℕ) (τ : D.what₂.Tau) (k : Matrix (Fin m) (Fin m) ℂ)
    (hk : k * sgnDiag p τ = sgnDiag p τ * k) (i j : Fin m) (hij : ((i : ℕ) < p τ ↔ ¬ (j : ℕ) < p τ)) : k i j = 0 := by sorry
