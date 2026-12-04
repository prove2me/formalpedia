-- Prove2me | solution 1 for GlobalTheory.LevelHecke.Pr.act_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:39:16.018694+00:00
-- url     : https://prove2.me/submissions/72ee82b1-c06b-4600-aa9b-2eb7f8224f3a

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Theorems.hex_90.hex_ea.Thm_GlobalTheory_LevelHecke_Pr_act_act
import Theorems.hex_c3.hex_88.Thm_GlobalTheory_LevelHecke_Pr_act_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]
namespace GlobalTheory.LevelHecke
namespace Pr
theorem _root_.solution (g : V ≃ₗ[R] V) : Function.Injective (Pr.act g : Pr R V k → Pr R V k) := by
  intro p q h
  have := congrArg (Pr.act g.symm) h
  rwa [Pr.act_act, Pr.act_act, LinearEquiv.self_trans_symm, Pr.act_refl, Pr.act_refl] at this
end Pr
end GlobalTheory.LevelHecke
