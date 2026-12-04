-- Prove2me | Theorems.hex_03.hex_1e.Thm_P2M_Formalism_IndefR_Fock_IoExist_inv_diagonal__3d6a538a5dd2
-- name    : P2M_Formalism_IndefR_Fock_IoExist_inv_diagonal__3d6a538a5dd2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:48:16.359331+00:00
-- url     : https://prove2.me/theorems/031e0ee5-d77c-5b07-9534-b69bb4a9783d
-- title:
--   P2 M Formalism Indef R Fock Io Exist inv diagonal  3d6a538a5dd2: P2 M Formalism Indef R Fock Io Exist inv diagonal  3d6a538a5dd2
-- statement:
--   The P2 M Formalism Indef R Fock Io Exist inv diagonal  3d6a538a5dd2 construction uses the P2 M Formalism Indef R Fock Io Exist inv diagonal  3d6a538a5dd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L464-L470
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/IoExist.lean#L464-L470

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

theorem P2M_Formalism_IndefR_Fock_IoExist_inv_diagonal__3d6a538a5dd2 {k : ℕ} (v : Fin k → ℂ) (hv : ∀ i, v i ≠ 0) :
    (Matrix.diagonal v)⁻¹ = Matrix.diagonal fun i => (v i)⁻¹ := by sorry

alias «Formalism».«IndefR».«Fock».«IoExist».«inv_diagonal'» := P2M_Formalism_IndefR_Fock_IoExist_inv_diagonal__3d6a538a5dd2
