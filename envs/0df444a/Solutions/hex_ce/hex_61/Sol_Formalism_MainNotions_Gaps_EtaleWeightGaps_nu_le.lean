-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.nu_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:14:22.629135+00:00
-- url     : https://prove2.me/submissions/fd4c5dfc-fe49-4472-87c6-d88bb93138a9

import Definitions.hex_e3.hex_d3.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LenAtEqZeroOfSubsingleton
import Definitions.hex_a8.hex_ac.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_VEtNonnegOfTied
import Theorems.hex_8d.hex_68.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_cc_le_cc
import Theorems.hex_d9.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_nu_le_of
import Theorems.hex_d1.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_tied_et

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {large₂ : SizeData₂ D} {K : KAdm} {H : KHyp} {S : Scal B} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ}
    {C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd CRm c Cf Af : ℝ} {T : ℕ}
    (hH1 : H1 large₂ X H S wL nus) (hT : G.Tied large₂ S CRm T c Gc Prw Ch Ah Cf Af)
    (hP : PolyDom (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka)
    (Q : LocalPointData G la) (hTie : Q.InTie S) (ζ : PtsG G la) :
    Q.nu S ζ ≤ nus la + max 0 (cc D large₂ C2 A2 CR wL) * vEt Q ζ :=
  nu_le_of hH1 Q ζ _ (cc_le_cc hP wL) (hTie ζ).1 (hTie ζ).2.1 (hTie ζ).2.2.1 (tied_et hT la)
end Formalism.MainNotions.Gaps.EtaleWeightGaps
