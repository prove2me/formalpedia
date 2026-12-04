-- Prove2me | solution 1 for GlobalTheory.LevelHecke.Pr.inc_act_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:20:34.126505+00:00
-- url     : https://prove2.me/submissions/fd29bfd9-0aef-4bad-b99c-443d27236062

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
theorem _root_.solution {res : R →+* k} {t : R} (p q : Pr R V k) (g : V ≃ₗ[R] V) :
    Pr.Inc res t (p.act g) (q.act g) ↔ Pr.Inc res t p q := by
  refine ⟨fun h => ?_, fun h => h.act g⟩
  have := h.act g.symm
  rwa [Pr.act_act, Pr.act_act, LinearEquiv.self_trans_symm, Pr.act_refl, Pr.act_refl] at this
end Pr
end GlobalTheory.LevelHecke
