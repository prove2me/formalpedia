-- Prove2me | solution 1 for UpperTheory.V.K.TorsBound.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:19:09.233187+00:00
-- url     : https://prove2.me/submissions/e84bbcc6-1d8c-46b0-8c14-af59f1d26400

import Definitions.hex_37.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardRed
import Definitions.hex_8b.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensCard
import Definitions.hex_96.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ChiTriv
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaDualCard
import Definitions.hex_11.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_ShaZmCard
import Definitions.hex_bd.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_CardH2QuotientLeSha
import Definitions.hex_e3.hex_7f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_PrimeLe
import Definitions.hex_b4.hex_d5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumGens
import Definitions.hex_23.hex_63.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumT
import Definitions.hex_2e.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_NumFin
import Definitions.hex_68.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_Reduction
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0f.hex_94.Thm_UpperTheory_V_K_numT


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology GlobalTheory.TateLimit
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.K
namespace UpperTheory.V.K
namespace TorsBound
theorem _root_.solution {C : ℝ} (h : TorsBound C) : ∃ C', TorsBoundPow C' := by
  obtain ⟨C', H⟩ := numT C
  exact ⟨C', fun L _ _ hL e he => ⟨(h L hL e he).1, (h L hL e he).2.trans
    (H e _ _ he Module.finrank_pos (Int.natAbs_pos.2 (discr_ne_zero L)))⟩⟩
end TorsBound
end UpperTheory.V.K
