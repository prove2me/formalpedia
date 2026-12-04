-- Prove2me | solution 1 for GlobalTheory.exists_cut_iso_pushforward_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:29:35.857872+00:00
-- url     : https://prove2.me/submissions/219b4422-6c67-499c-8ebe-4fed4074e198

import Mathlib
import Definitions.hex_a8.hex_97.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_FiniteCohPushforwardIffOfIsClosedImmersion
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Theorems.hex_96.hex_7b.Thm_P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d
import Theorems.hex_88.hex_55.Thm_GlobalTheory_IsMulBy_exists_cokernel_iso
import Theorems.hex_10.hex_ad.Thm_GlobalTheory_isMulBy_cutHom
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_cc.hex_05.Thm_GlobalTheory_Twist_isQuasicoherent_twist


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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.QCoh GlobalTheory.Twist
open GlobalTheory.ThickeningDetermines (secIdeal exists_mem_chart associated_germ_sec)
universe v
open GlobalTheory
variable {X : Scheme.{0}} {L : LB X} (F : X.Modules) (hL : L.IsLB) (s : L.Sec)
namespace GlobalTheory
theorem _root_.solution [F.IsQuasicoherent] :
    ∃ e : cut F hL s ≅ (Scheme.Modules.pushforward (secIdeal hL s).subschemeι).obj
        ((Scheme.Modules.pullback (secIdeal hL s).subschemeι).obj F),
      cutπ F hL s ≫ e.hom =
        (Scheme.Modules.pullbackPushforwardAdjunction (secIdeal hL s).subschemeι).unit.app F :=
  have := isQuasicoherent_twist (F := F) (isLB_lbZPow hL (-1))
  (isMulBy_cutHom F hL s).exists_cokernel_iso hL
    (E := (Scheme.Modules.pushforward _).obj ((Scheme.Modules.pullback _).obj F)) _
    (surjective_and_ker_unit_subschemeι _ F)
end GlobalTheory
