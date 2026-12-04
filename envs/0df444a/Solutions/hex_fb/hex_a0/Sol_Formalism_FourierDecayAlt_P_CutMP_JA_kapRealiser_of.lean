-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.kapRealiser_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:55.063608+00:00
-- url     : https://prove2.me/submissions/1af1169f-da12-4715-82bd-297e5352f462

import Definitions.hex_5b.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddSSn
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_1b.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABddKap
import Theorems.hex_70.hex_ea.Thm_Formalism_FourierDecayAlt_P_BigCellHermitian_gqDom
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP
open Formalism.QuantumDeterminants
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (hC : DatumCompose) (hG : SSn.SSnGeom) (hR : KapRep) : KapRealiser := by
  obtain ⟨K1, hK1, hG⟩ := hG
  obtain ⟨K2, hK2, hR⟩ := hR
  refine ⟨max K1 K2, le_max_of_le_left hK1, ?_⟩
  intro Cc Cb hCc hCb E _ _ _ Wp Wq _ _ _ _ _ _ S T f χ ν' m₀ top A₀ hB v e hFr hGa hQQ κ
  obtain ⟨a, a', ι, hD⟩ := hG Cc Cb (le_trans (le_max_left _ _) hCc) (le_trans (le_max_left _ _) hCb)
    E Wp Wq S T f χ ν' m₀ top A₀ hB v
  obtain ⟨Φ, Φa, hΦ, hK⟩ := hR Cc (le_trans (le_max_right _ _) hCc) E Wp Wq S T f χ ν' m₀ top A₀ hB v e hFr hGa hQQ κ
  have hBg : 0 ≤ Cb * ((S.G.r : ℝ) + 1) :=
    mul_nonneg (le_trans (le_trans hK1 (le_max_left _ _)) hCb) (by positivity)
  obtain ⟨c, ca, h1, h2, h3, h4, h5, h6, h7, hval⟩ := hC E Wp Wq S T v _ a a' ι Φ Φa hBg hD hΦ
  refine ⟨c, ca, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro x hx ρ A
  have hPl : Q.IsPlace (D.parOf S v) (T v).base.z (T v).base.z' (T v).base.π (T v).base.π' :=
    (hB.1.2.2.2.1.2 v).2.2.2.1
  have hTT : (D.parOf S v).TT = Tz S.G.k S.G.r (T v).base.z * Tz S.G.k S.G.r (T v).base.z' := by
    rw [hPl.2.2.2.1, hPl.2.2.2.2.1]; rfl
  have hxq : x ∈ Formalism.FourierDecayAlt.JF.QDom S.G.k S.G.r (T v).base.z (T v).base.z' := ⟨hx.1, hTT ▸ hx.2⟩
  have hgq := Formalism.FourierDecayAlt.P.BigCellHermitian.gqDom (T v).base hxq
  have hpos : B.gq (T v).base x ∈ B.GPos (T v).base := ⟨hgq.1, hgq.2.2⟩
  obtain ⟨e1, e2, e3⟩ := hD.2.2.2.2.2.2.2 x hx
  rw [hval _ hpos, e1, e2, e3]
  exact hK x hx ρ A
end Formalism.FourierDecayAlt.P.CutMP.JA
