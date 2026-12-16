-- Prove2me | Theorems.hex_31.hex_95.Thm_Formalism_L2_KerInert_AdmGA_admissible_of_charts
-- name    : Formalism.L2.KerInert.AdmGA.admissible_of_charts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:13:56.062088+00:00
-- url     : https://prove2.me/theorems/31954409-09f4-5b37-a099-af57ed05cdea
-- title:
--   Adm GA: admissible of charts
-- statement:
--   The Adm GA construction uses the admissible of charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L87-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/LocalModelLatticesAdmissibleSmall.lean#L87-L95

import Definitions.hex_c6.hex_88.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepAdmRec
import Definitions.hex_2a.hex_94.Def_Formalism_LocalToGlobal_InertKernelTheory_ScalG
import Definitions.hex_e3.hex_a1.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepLt
import Definitions.hex_46.hex_a6.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FrecAt
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_3b.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalModelLatticesAdmissibleSmall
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

theorem Formalism.L2.KerInert.AdmGA.admissible_of_charts (hfin : ∀ j c, (X.Lv.lev j c).FinClasses) (cp : ChartPts X D) (a : 𝓞 D.host.E)
    (bad : Finset (HeightOneSpectrum (𝓞 D.host.F)))
    (h0 : ∀ j (L0 : X.Lt j), L0 ∈ repOf X.Lv hfin j → ChartOK cp a j L0)
    (h1 : ∀ j (La' : X.Lt (j + 1)), (X.Pj (j + 1)).IsLatTup La'.2 → ChartOK cp a (j + 1) La') :
    Formalism.L2.KerInert.KG.AdmG X hfin D (fdOfCharts cp a bad) := by sorry
