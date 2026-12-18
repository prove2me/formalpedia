-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.tendsto_deg_mbarOf_and_nef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T23:57:31.759809+00:00
-- url     : https://prove2.me/submissions/c9f9b0e2-8ca8-46d4-af1e-867bf2313c6f

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_81.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersection
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_tendsto_deg
import Theorems.hex_a0.hex_91.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_nef_of_eventually
import Theorems.hex_62.hex_9f.Thm_GlobalTheory_CovHt_Link_DegreePolynomialContinuity_qDiv_mbarOf_wtR
import Theorems.hex_b5.hex_64.Thm_GlobalTheory_CovTop_Deep_Good_deg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal TensorProduct
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
namespace GlobalTheory.CovHt.Link
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (s : FinalTheorems S κ) (Φ : s.Flag) (L : CmList A) (x : ToroidalCompactificationData s) (P : Mean4O.PolOf x Φ) (B : ℝ) (u : AllWt.Weight S.Dw) (k : s.Comp), Tendsto (fun r : ℚ => (mbarOf P B (wtR L u) r k).deg) (𝓝[>] 0) (𝓝 ((Φ.C k).Y.inter fun _ => (Φ.C k).Lw u : ℝ)) ∧ ((∀ᶠ r : ℚ in 𝓝[>] 0, (Φ.C k).Y.nef (mbarOf P B (wtR L u) r k).D) → (Φ.C k).Y.nef ((Φ.C k).Lw u)) := by
  intro D A N j S κ s Φ L x P B u k
  have h := fun (r : ℚ) (hr : 0 < r) => DegreePolynomialContinuity.qDiv_mbarOf_wtR S Φ k P B L u hr
  exact ⟨DegreePolynomialContinuity.tendsto_deg _ _ _ h, DegreePolynomialContinuity.nef_of_eventually _ _ _ h⟩
end GlobalTheory.CovHt.Link
