-- Prove2me | Theorems.hex_48.hex_02.Thm_Formalism_L2_SG_Pf_BBTie_bt_isFrame
-- name    : Formalism.L2.SG.Pf.BBTie.bt_isFrame
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:08:48.851405+00:00
-- url     : https://prove2.me/theorems/480242e3-c299-5fe9-85a5-5f26c87eb27a
-- title:
--   BBTie: bt is Frame
-- statement:
--   The BBTie construction uses the bt is Frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1361-L1422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalDiscriminantIsUnit.lean#L1361-L1422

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
variable (Z : LocDat D)

theorem Formalism.L2.SG.Pf.BBTie.bt_isFrame (hS : LocSatC D Z) (hD : LocDiffC D Z) (p : PlF D) {T : ℕ}
    (F : FlagG (VS D) D.R.rS (T : D.host.E)) (Λ : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ.FG)
    (hXL : XLam Λ ⟨F, F.z⟩ = XS D F) (hz : F.z ∈ Λ)
    (hprim : ∀ c : D.host.E, c • F.z ∈ Lsub Λ ⟨F, F.z⟩ → ∃ o : 𝓞 D.host.E, (o : D.host.E) = c)
    (sg : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (hsg : ∀ a, sg a * sg a = 1) (hsgl : sg (Fin.last D.R.rS) = 1)
    (ξ : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) (𝓞 D.host.E)) (h1 : ∀ a b, b < a → ξ a b = 0)
    (h2 : ∀ a, ξ a a = 1) (hli0 : LinearIndependent D.host.E F.fvec) (hT : T ≠ 0) :
    (locH Z p).IsFrame (lattice₂ D Z.M p Λ) D.R.rS
      (fun a => (sg a * frFac Z.δ p a) • baseChange₂ D p (frameAct F.fvec ξ⁻¹ a)) (T : (D.s.atP p).Fp) := by sorry
