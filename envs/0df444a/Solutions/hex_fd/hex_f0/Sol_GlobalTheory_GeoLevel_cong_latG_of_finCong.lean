-- Prove2me | solution 1 for GlobalTheory.GeoLevel.cong_latG_of_finCong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:55:08.682965+00:00
-- url     : https://prove2.me/submissions/d483565b-730c-43da-9a37-84681d5c3c76

import Mathlib
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_ed.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExistsStatement
import Definitions.hex_7b.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelLiftFiniteCongruenceStatement
import Definitions.hex_08.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceEndomorphismStatement
import Definitions.hex_d5.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceLatticeFractionalMultipleAgree
import Definitions.hex_91.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedLatticeMapRadical
import Theorems.hex_0c.hex_20.Thm_GlobalTheory_AdLat_Translate_hat_smul_int
import Theorems.hex_ca.hex_b6.Thm_GlobalTheory_Member_AALev_congruences_agree
import Theorems.hex_11.hex_e1.Thm_GlobalTheory_Member_AALev_hat_smul_int
import Theorems.hex_35.hex_dd.Thm_GlobalTheory_Member_AALev_latHat_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Lev GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts GlobalTheory.GeoLevel
open GlobalTheory.Member (FinCong IotaOK)
open GlobalTheory.LevelCusp (IsMatch)
open GlobalTheory.Dict (castFr)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
namespace GlobalTheory.GeoLevel
theorem _root_.solution {D : D7} {V : HSp D} {M : ℕ} {k : GA D V} (hk : FinCong V M k)
    {a : Fin V.rank → D.host.E} (ha : a ∈ latG V 1) :
    ∃ w ∈ latGHat V 1, (finHom V k).1 *ᵥ finVec V a - finVec V a = M • w := by
  refine ((GlobalTheory.Member.AALev.congruences_agree D V k).2 M ⊤).1 (fun b _ z hz => hk _ ?_) a (by rwa [Submodule.top_smul])
  rw [GlobalTheory.Member.AALev.latHat_eq] at hz ⊢
  exact GlobalTheory.Member.AALev.hat_smul_int _ b hz
end GlobalTheory.GeoLevel
