-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.Steps.qDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:11.036147+00:00
-- url     : https://prove2.me/submissions/2fcdd305-0680-4d48-96c6-800d57c1c611

import Definitions.hex_ff.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_BasisOne
import Definitions.hex_da.hex_a3.Def_Development_EtaleCohomology_EtaleTrace_FrobTraceOf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_f1.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_IntOne
import Theorems.hex_00.hex_bd.Thm_P2M_UpperTheory_Gal_KunnethLefschetz_Steps_low__790271164b49
import Theorems.hex_ae.hex_d7.Thm_UpperTheory_Gal_KunnethLefschetz_Steps_gysQ
import Theorems.hex_9d.hex_26.Thm_UpperTheory_Gal_KunnethLefschetz_Steps_tr_int
import Theorems.hex_66.hex_35.Thm_P2M_UpperTheory_Gal_KunnethLefschetz_Steps_detect__aa59d98004f7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.EtaleTrace
open scoped TensorProduct DirectSum
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz
open UpperTheory.Gal.KunnethLefschetz.Steps
variable (H : Steps) (hI : In) (hT : TrIn) (l : ℕ) [Fact l.Prime] (k : Type) [Field k] [IsAlgClosed k] (hl : (l : k) ≠ 0)
include H hI hl
include hT
omit hl [IsAlgClosed k]
namespace UpperTheory.Gal.KunnethLefschetz.Steps
theorem _root_.solution : QDual := by
  intro l _ k _ _ hl d X p hp hP hX
  obtain ⟨G⟩ := H.gysQ hI l k hl
  obtain ⟨lam, h0, h1⟩ := H.tr_int hI hT l k hl G d p hp hP hX
  exact H.dual l k hl d p hp hX (H.ring hI l) (H.low' hI l k hl) lam (H.detect' hI hT l k hl G d p hp lam h1) h0
end UpperTheory.Gal.KunnethLefschetz.Steps
