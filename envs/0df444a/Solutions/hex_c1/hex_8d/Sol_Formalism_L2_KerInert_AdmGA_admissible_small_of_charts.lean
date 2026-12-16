-- Prove2me | solution 1 for Formalism.L2.KerInert.AdmGA.admissible_small_of_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:22:02.808893+00:00
-- url     : https://prove2.me/submissions/ee938015-8401-4fd3-a467-ea81f7f79751

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
import Theorems.hex_e0.hex_57.Thm_Formalism_L2_KerInert_AdmGA_kerN_sd
import Theorems.hex_df.hex_f5.Thm_Formalism_L2_G_Pend_repOf_lat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.L2.GlobalTheoryTheory.Comp
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmGA
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.PairingIndexBounds.F
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {p : ℕ} [Fact p.Prime] {X : Sys p} {D : D7}
namespace Formalism.L2.KerInert.AdmGA
theorem _root_.solution (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (cp : ChartPts X D) (a : 𝓞 D.host.E)
    (bad : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (h : ∀ j (La : X.Lt j), j ≤ X.mm → (X.Pj j).IsLatTup La.2 → ChartOK cp a j La) :
    Formalism.L2.KerInert.RepLt.AdmGLt X hfin D (fdOfCharts cp a bad) := by
  intro j hj L0 hL0 La' hLa'
  obtain ⟨e1, s1⟩ := kerN_sd cp a bad j L0 (h j L0 (Nat.le_of_lt hj) (repOf_lat X.Lv hfin j L0 hL0))
  obtain ⟨e2, s2⟩ := kerN_sd cp a bad (j + 1) La' (h (j + 1) La' hj hLa')
  exact ⟨e1, e2, s1, s2⟩
end Formalism.L2.KerInert.AdmGA
