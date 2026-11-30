-- Prove2me | Theorems.hex_2b.hex_9d.Thm_Formalism_L2_SG_Pf_haarOnSet_isHaar
-- name    : Formalism.L2.SG.Pf.haarOnSet_isHaar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:01:45.678076+00:00
-- url     : https://prove2.me/theorems/2b9d0fb4-cd9b-45c3-b68a-ef491ae7288d
-- title:
--   Pf: haar On Set is Haar
-- statement:
--   The Pf construction uses the haar On Set is Haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HaarOn.lean#L27-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HaarOn.lean#L27-L111

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_fb.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HaarOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure Topology
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

theorem Formalism.L2.SG.Pf.haarOnSet_isHaar (H : Subgroup G) (hH : IsClosed (H : Set G)) (μ : Measure G) (hσ : SigmaFinite μ)
    (h0 : μ ≠ 0) (hc : μ (H : Set G)ᶜ = 0) (hinv : ∀ s ∈ H, μ.map (fun x => s * x) = μ) :
    (μ.comap ((↑) : H → G)).IsHaarMeasure ∧ (∀ K : Set G, IsCompact K → μ K < ⊤) ∧
      ∀ U : Set G, IsOpen U → (U ∩ (H : Set G)).Nonempty → 0 < μ U := by sorry
