-- Prove2me | Theorems.hex_26.hex_0b.Thm_Formalism_L2_SG_Pf_BBTie_bt_span_tri
-- name    : Formalism.L2.SG.Pf.BBTie.bt_span_tri
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:08:56.340239+00:00
-- url     : https://prove2.me/theorems/260ba040-6a7a-561c-991b-361bb113bbf2
-- title:
--   BBTie: bt span tri
-- statement:
--   The BBTie construction uses the bt span tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L339-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L339-L356

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.BBTie.bt_span_tri {n : ℕ} (φ : Fin n → (D.s.atP p).Ep)
    (hφ : ∀ c b : Fin n, c ≤ b → ∃ k ∈ (Z.M p).L.O, φ b = k * φ c)
    (v : Fin n → (VS D).V) (ξ : Matrix (Fin n) (Fin n) (𝓞 D.host.E))
    (h1 : ∀ a b, b < a → ξ a b = 0) (h2 : ∀ a, ξ a a = 1) :
    Submodule.span (Z.M p).L.O (Set.range fun b => φ b • baseChange₂ D p (frameAct v ξ⁻¹ b)) =
      Submodule.span (Z.M p).L.O (Set.range fun b => φ b • baseChange₂ D p (v b)) := by sorry
