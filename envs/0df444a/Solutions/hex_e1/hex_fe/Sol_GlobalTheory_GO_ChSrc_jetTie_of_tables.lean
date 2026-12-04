-- Prove2me | solution 1 for GlobalTheory.GO.ChSrc.jetTie_of_tables
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:59.696815+00:00
-- url     : https://prove2.me/submissions/be5858b4-bbeb-4c04-9bdb-53ece0150022

import Mathlib
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalRingCardinality_DataForms
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_GO_map_jetMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GO
open NumberField Formalism.L2.Col Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Forms
open GlobalTheory.GO.ChSrc
variable {X : Fields} {R : Ranks} (A : ChSrc X R) (σ : X.K →+* ℂ)
namespace GlobalTheory.GO.ChSrc
theorem _root_.solution (hc : X.Tau → HCParam R) (cD : X.Tau → ℂ) (Th : A.ThFam)
    (h : ∀ i, i < R.m → ∀ c c', ∃ T : (Formalism.L2.Ker.DVar X.Tau (R.N i) (R.N (i + 1)) →₀ ℕ) → X.K, ∀ x,
      (A.eV (i + 1) (A.ker i c c' x)).1 = Formalism.L2.Ker.jetMap T (nuEnd hc i) (A.eV i x).1 ∧
      ∀ μ ∈ (Formalism.L2.Ker.subD X.K X.Tau (R.N i) (R.N (i + 1))
          ((A.eV i x).1 * ∏ τ, Formalism.L2.Ker.frDet X.K (R.N i) τ ^ nuEnd hc i τ)).support,
        σ (T (μ.comapDomain Sum.inr Sum.inr_injective.injOn)) =
          A.rho i c * A.rho' i c' * Formalism.L2.Ker.jetC cD (Th i c c') (μ.comapDomain Sum.inr Sum.inr_injective.injOn)) :
    A.JetTie σ hc (A.jetTh cD Th) := by
  intro i hi c c' x
  obtain ⟨T, hT⟩ := h i hi c c'
  rw [(hT x).1]
  exact map_jetMap σ T _ _ _ _ (hT x).2
end GlobalTheory.GO.ChSrc
