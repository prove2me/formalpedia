-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.conclAtM_of_atMInputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:05:19.507488+00:00
-- url     : https://prove2.me/submissions/080f957a-0c49-4eed-8c36-49704a46951b

import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
import Definitions.hex_4c.hex_e7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfInputs
import Theorems.hex_09.hex_71.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_combBound_of_depthAtM
import Theorems.hex_6d.hex_10.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_shareRho_of_shareRhoT
import Theorems.hex_47.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pageGd4_iff
import Theorems.hex_b6.hex_68.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_polyDom4_iff
import Theorems.hex_32.hex_5b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_named_inputs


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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (large₂ : SizeData₂ D) (X : Prov D B P) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR CT : ℝ)
    (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (S : Scal B) (ka wL wF : WeightFamilies.Wt D j) (T nP nW : ℕ) (h0 : ℝ)
    (nus : HeightOneSpectrum (𝓞 B.KO) → ℝ)
    (hH : HypC large₂ (X j h1 h2) H C2 A2 CR 0 CT S ka wL wF T nP nW h0 nus)
    (lA : LatAt B j ka) (sA : SupBoundByL2AtWeight large₂ B j ka K.CG K.AG) (mA : LAMwAt large₂ B j ka K.CL K.AL)
    (qA : j < D.R.m → QAt large₂ B j ka K.CRm H.CK Ch Ah Cq Aq T (cc D large₂ C2 A2 CR wL))
    (G : GlobalFamilyData (X j h1 h2) ka wL wF) (Gc PH Prw Pet Pd : ℝ)
    (tW : G.TiedW S Gc Prw) (tTh : G.TiedTh S Gc) (tZ : G.TiedZ S T Gc)
    (tQ : G.TiedQ large₂ S K.CRm T (cc D large₂ C2 A2 CR wL) Ch Ah) (tEt : G.TiedEt large₂ K.Cf K.Af)
    (dH : DeepHerm (X j h1 h2) ka) (dS : DeepSubMul (X j h1 h2)) (dL : DeepLogD (X j h1 h2) ka Pd)
    (pG : PageGd4 (X j h1 h2) ka large₂ K.CG K.AG Pd)
    (sRd : ShareRd (D := D) (j := j) T G.del ((X j h1 h2).rk ka (B.Mlat j ka)))
    (sRho : ShareRhoT (D := D) (j := j) T G.rz G.rq ((X j h1 h2).rk ka (B.Mlat j ka)))
    (sRhoP : ShareRhoP (D := D) (j := j) T G.rq ((X j h1 h2).rk ka (B.Mlat j ka)))
    (hP : PolyDom4 (j := j) D B large₂ K H C2 A2 CR Ch Ah Cq Aq Gc PH Prw Pet Pd ka)
    (iZ : ∀ la, InContainZ G la S T) (iM : ∀ la, InContainM G la K.CRm T (cc D large₂ C2 A2 CR wL))
    (hA : D.R.m ≤ j → AtMInputs G S T Gc PH Prw Pet) :
    ConclAtM large₂ (X j h1 h2) S ka wL wF T nus := by
  intro hj hd
  obtain ⟨Qf, iB, iC, iT, iL, hHt⟩ := hA hj
  exact theorem_zero_of_named_inputs large₂ X K H Ch Ah Cq Aq C2 A2 CR CT j h1 h2 S ka wL wF T nP nW h0 nus hH lA sA mA qA G Gc PH Prw Pet Pd
    Qf tW tTh tZ tQ tEt dH dS dL (pageGd4_iff.mp pG) sRd (shareRho_of_shareRhoT hj tQ sRho) sRhoP
    (polyDom4_iff.mp hP) iB iC iT iL iZ iM (combBound_of_depthAtM hj hd) hHt
end Formalism.MainNotions.Gaps.EtaleWeightGaps
