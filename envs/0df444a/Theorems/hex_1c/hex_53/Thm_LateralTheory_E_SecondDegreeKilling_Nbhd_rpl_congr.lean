-- Prove2me | Theorems.hex_1c.hex_53.Thm_LateralTheory_E_SecondDegreeKilling_Nbhd_rpl_congr
-- name    : LateralTheory.E.SecondDegreeKilling.Nbhd.rpl_congr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T22:37:36.037473+00:00
-- url     : https://prove2.me/theorems/1c53a5a0-f581-55a1-b4e4-fafbe3ce945c
-- title:
--   Nbhd: rpl congr
-- statement:
--   The Nbhd construction uses the rpl congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/LeafKill2Of.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SecondDegreeKilling/LeafKill2Of.lean#L10-L13

import Definitions.hex_2f.hex_64.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling
import Definitions.hex_c0.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_HkpullComp
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SecondDegreeKilling LateralTheory.E.SecondDegreeKilling.Nbhd
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.SecondDegreeKilling.Comp

theorem LateralTheory.E.SecondDegreeKilling.Nbhd.rpl_congr (q : ℕ) (i : ℤ) {U E U' E' : Scheme.{0}} (f : U ⟶ E) (f' : U' ⟶ E') (u₁ u₂ : U' ⟶ U) (e₁ e₂ : E' ⟶ E)
    (h₁ : f' ≫ e₁ = u₁ ≫ f) (h₂ : f' ≫ e₂ = u₂ ≫ f) (hu : u₁ = u₂) (he : e₁ = e₂) (n : ℤ) :
    rpl q i f f' u₁ e₁ h₁ n = rpl q i f f' u₂ e₂ h₂ n := by sorry
