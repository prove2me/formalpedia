-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.deepGW_of_setC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:35:17.535081+00:00
-- url     : https://prove2.me/submissions/f513dcbf-da85-4d0b-b9be-bd10e5458d29

import Definitions.hex_2e.hex_75.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GlobalFamilyData
import Definitions.hex_a2.hex_4d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VanishingOrderLeWeightSize
import Theorems.hex_54.hex_3c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_deepGW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.SizeBoundsAlt
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (large₂ : SizeData₂ D) (X : PJ D B P j) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) {ka wL wF : WeightFamilies.Wt D j}
    (G : GlobalFamilyData X ka wL wF) (S : Scal B) (CRm : ℝ) (T nP nW : ℕ) (h0 CK C1 A1 c Gc Prw Ch Ah Cf Af CG AG CL AL Pd : ℝ)
    (hC : SetC large₂ X CK C1 A1 ka wL wF T nP nW h0)
    (hT : G.Tied large₂ S CRm T c Gc Prw Ch Ah Cf Af) (hI : DeepIn X ka large₂ CG AG Pd) (hG0 : 0 ≤ Gc) (hP0 : 0 ≤ Prw)
    (hlat : WeightAlgebra.adm1 B) (hLAM : LAMw large₂ B CL AL) (hS2 : WeightFamilies.adm2 large₂ B CG AG) :
    Summable (fun la => (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la) ∧
      ∑' la, (SizeBoundsAlt.gaussC (B.Mlat j ka) G.zc la : ℝ) * X.lN la ≤
        G.rz * ((2 * Gc + Prw + WeightFamilies.PP0v D large₂ CL AL * (1 + Real.log ka.size) + 3 / 2 * (Pd + PO D large₂)) * ka.size) := by
  obtain ⟨hk, -, -, -, -, -, -, -, -, -, -, -, -, hV, hIL, hIF, -, -, hD, -, -, h40, -, -, hO, -⟩ := hC
  exact deepGW large₂ X h1 h2 G S CRm T nP nW c Gc Prw Ch Ah Cf Af CG AG CL AL Pd hIF hIL.1 (hk.trans hV) hD
    (lt_of_lt_of_le (by norm_num) h40) hT hI hG0 hP0 hlat hLAM hS2 hO
end Formalism.MainNotions.Gaps.EtaleWeightGaps
