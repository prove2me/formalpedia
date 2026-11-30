-- Prove2me | solution 1 for GlobalTheory.PDA.isDPNilpotent_iff_exists_isLevel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:24.34374+00:00
-- url     : https://prove2.me/submissions/726bc58d-9ae7-4722-a97d-84db02559c50

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_a0.hex_a4.Thm_GlobalTheory_PDA_isLev_iff_prod
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open DividedPowers
open GlobalTheory GlobalTheory.PDA
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] PDPoly.ring PDPoly.alg
set_option autoImplicit false
open DividedPowers
variable {B : Type} [CommRing B] {J : Ideal B}
attribute [instance] _root_.GlobalTheory.PDA.PDPoly.ring
  _root_.GlobalTheory.PDA.PDPoly.alg
namespace GlobalTheory.PDA
namespace _root_.GlobalTheory.PDA
theorem _root_.solution (δ : DividedPowers J) :
    _root_.GlobalTheory.Cris.IsNilDP δ ↔ ∃ N, _root_.GlobalTheory.PDA.IsLev δ N := by
  unfold _root_.GlobalTheory.Cris.IsNilDP
  exact exists_congr fun N => (_root_.GlobalTheory.PDA.isLev_iff_prod δ N).symm
end _root_.GlobalTheory.PDA
end GlobalTheory.PDA
