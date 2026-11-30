-- Prove2me | solution 1 for GlobalTheory.GenSep.cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:27:58.144995+00:00
-- url     : https://prove2.me/submissions/d3942c44-200a-4596-88bd-2b5e7a165553

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_1e.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSPf
import Definitions.hex_86.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_SecPtRed
import Definitions.hex_84.hex_5f.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompFin
import Definitions.hex_ae.hex_4b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraMapOLInjective
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_35.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountQAtStGenericSectionPrimes
import Definitions.hex_97.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_AlgebraMapMemMax
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuations
import Theorems.hex_88.hex_68.Thm_GlobalTheory_GenSep_exists_ratio
import Theorems.hex_7d.hex_e9.Thm_GlobalTheory_GenSep_exists_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.T0
open GlobalTheory GlobalTheory.GenSep
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO))
  (N : ℕ) {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
variable {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
namespace GlobalTheory.GenSep
theorem _root_.solution {F : Type} [Field F] (ev : Rp X la N →+* F) (hu : IsUnit (ev (sec X la w 0))) (τ : Ω →+* F) (σ : F)
    (hσ : σ ≠ 0) (hB : CurveLoc.BirAt X N w gF)
    (ha : ∀ (u : WeightFamilies.Wt D j) (G : B.Cusp j u), gF (X.inc u G) = 0 → ev (emb X la N (X.inc u G)) = 0)
    (hc : ∀ (k : ℕ) (G : X.Forms), emb X la N G ∈ Vw X la N (addL (wt0 D j) wL k) →
      ev (emb X la N G) = τ (gF G) * σ ^ k) (u : WeightFamilies.Wt D j) (G G' : B.Cusp j u) :
    τ (gF (X.inc u G)) * ev (emb X la N (X.inc u G')) = τ (gF (X.inc u G')) * ev (emb X la N (X.inc u G)) := by
  by_cases h0 : gF (X.inc u G') = 0
  · rw [ha u G' h0, h0, map_zero, zero_mul, mul_zero]
  obtain ⟨m, p, q, hp, hpq⟩ := exists_ratio X N w gF hB (exists_ne X la N w gF ev hu τ σ hc)
    (gF (X.inc u G) / gF (X.inc u G'))
  obtain ⟨H1, hH1⟩ := X.inc_mul u _ G p
  obtain ⟨H2, hH2⟩ := X.inc_mul u _ G' q
  have h1 := ha _ (H1 - H2) (by
    rw [map_sub, map_sub, ← hH1, ← hH2, map_mul, map_mul, ← hpq]
    field_simp
    ring)
  rw [map_sub, map_sub, map_sub, ← hH1, ← hH2, map_mul, map_mul, map_mul, map_mul,
    hc m _ (emb_mem_Vw X la N _ p), hc m _ (emb_mem_Vw X la N _ q), ← hpq, map_mul, map_div₀, sub_eq_zero] at h1
  have h2 : τ (gF (X.inc u G')) ≠ 0 := (map_ne_zero τ).2 h0
  have h3 : τ (gF (X.inc _ p)) * σ ^ m ≠ 0 := mul_ne_zero ((map_ne_zero τ).2 hp) (pow_ne_zero _ hσ)
  apply mul_right_cancel₀ h3
  rw [mul_assoc (τ (gF (X.inc u G'))), h1]
  field_simp
end GlobalTheory.GenSep
