-- Prove2me | Theorems.hex_3f.hex_68.Thm_PI_MassDataKppVolLemmas_Comp_piV_mat
-- name    : PI.MassDataKppVolLemmas.Comp_piV_mat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:11:10.77433+00:00
-- url     : https://prove2.me/theorems/3f68f9a6-d32d-5180-8afc-d83ecb1d205a
-- title:
--   Mass Data Kpp Vol Lemmas: Comp pi V mat
-- statement:
--   The Mass Data Kpp Vol Lemmas construction uses the Comp pi V mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalVolumeIndices/CompPiVLocGSame.lean#L63-L67

import Mathlib
import Definitions.hex_08.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_Bridge
import Definitions.hex_a7.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_LocBEOfNatCast
import Definitions.hex_6b.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalVolumeIndices_CompPiVLocGSame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.MassDataKppVolLemmas
open scoped TensorProduct Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Measures NumberField IsDedekindDomain
open Formalism.MainNotions.S (AutInst)
variable (I : AutInst)

theorem PI.MassDataKppVolLemmas.Comp_piV_mat (v : HeightOneSpectrum (𝓞 I.F)) (h : HA (Af I.F) I.cm.sig I.J) :
    ((HA.mat (Fv I.F v) I.cm.sig I.J (piV I v h) : GL (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Fv I.F v ⊗[I.F] I.E)) =
    ((HA.mat (Af I.F) I.cm.sig I.J h : GL (Fin I.n) (Af I.F ⊗[I.F] I.E)) :
      Matrix (Fin I.n) (Fin I.n) (Af I.F ⊗[I.F] I.E)).map (tensMap (E := I.E) (evalV I.F v)) := by sorry
