-- Prove2me | solution 1 for GlobalTheory.LocM.HTm.htIdl_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:06:10.541191+00:00
-- url     : https://prove2.me/submissions/12ce6917-7d6e-450a-ae23-8b88c0bb2eee

import Mathlib
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_27.hex_cc.Thm_P2M_GlobalTheory_KernelNoTorsion_torsionLift___104fe53c2c33


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.ShFam
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC freeModule freeBasis sectionsHom)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf
open GlobalTheory.KernelNoTorsion (torsionLift torsionLift_ι)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.HTm
open EigenSplit (IsSplitting eigenSub baseChangeAction tensorAction)
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} (ct : At S κ p) (Z : ct.Mdl)
variable {Z} {n : ℕ} (h : HTOn Z n) (σ : D.host.E →+* ℂ)
namespace GlobalTheory.LocM.HTm
theorem _root_.solution (H : ∀ x ∈ (htIdeal ct h).support, x ∉ Z.opn) : (htIdl ct h).1 = htIdeal ct h :=
  congrArg Subtype.val (dif_pos H : htIdl ct h = _)
end GlobalTheory.LocM.HTm
