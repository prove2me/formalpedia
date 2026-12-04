-- Prove2me | solution 1 for Formalism.MainNotions.J.level_prime_splits_totally_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:29:54.531776+00:00
-- url     : https://prove2.me/submissions/d1afc6a7-9964-4e81-98ad-38b747728fb4

import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_2c.hex_48.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLz
import Theorems.hex_be.hex_35.Thm_Formalism_BasicNotions_D7_T_mod_cond
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_89.hex_a3.Thm_Formalism_MainNotions_J_finrank_F_eq
import Theorems.hex_e9.hex_0d.Thm_Formalism_MainNotions_J_splits_sub
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_cc.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_521c826d1ac5


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (u : D.what₂.Word) : StandardLattice.SplitsF D (D.mem u).A.T := by
  have : Fact (D.mem u).A.T.Prime := ⟨(D.mem u).A.T_prime⟩
  have h := Formalism.BasicNotions.Examples₂.placesOver_ncard_of_split D.host (D.mem u).A.T (D.T_mod_cond u)
  have h' := splits_sub D.host.F (D.mem u).A.T D.host.E (D.mem u).A.T_prime h
  rw [finrank_F_eq] at h'
  exact h'
end Formalism.MainNotions.J
