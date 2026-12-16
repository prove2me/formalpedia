-- Prove2me | Theorems.hex_39.hex_d9.Thm_GlobalTheory_FlagMod_FieldFlag_Glue_initSpan_le_of_away
-- name    : GlobalTheory.FlagMod.FieldFlag.Glue.initSpan_le_of_away
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:41:03.683379+00:00
-- url     : https://prove2.me/theorems/39d9737b-bb09-53de-a34e-cd9a85154632
-- title:
--   Glue: init Span le of away
-- statement:
--   The Glue construction uses the init Span le of away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundlePointCarryingOfLocal.lean#L69-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagBundlePointCarryingOfLocal.lean#L69-L86

import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagBundlePointCarryingOfLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
noncomputable section
open GlobalTheory GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag GlobalTheory.FlagMod.FieldFlag.Glue

theorem GlobalTheory.FlagMod.FieldFlag.Glue.initSpan_le_of_away {R : Type} [CommRing R] {ι : Type} (s : ι → R) (hs : Ideal.span (Set.range s) = ⊤)
    {m n : ℕ} (u v : Fin m → Fin n → R) (j : ℕ)
    (h : ∀ i, initSpan (Localization.Away (s i)) (fun a t => algebraMap R (Localization.Away (s i)) (u a t)) j ≤
      initSpan (Localization.Away (s i)) (fun a t => algebraMap R (Localization.Away (s i)) (v a t)) j) :
    initSpan R u j ≤ initSpan R v j := by sorry
