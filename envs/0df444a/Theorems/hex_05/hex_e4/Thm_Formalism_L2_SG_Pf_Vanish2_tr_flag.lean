-- Prove2me | Theorems.hex_05.hex_e4.Thm_Formalism_L2_SG_Pf_Vanish2_tr_flag
-- name    : Formalism.L2.SG.Pf.Vanish2.tr_flag
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:58.287472+00:00
-- url     : https://prove2.me/theorems/05e40935-5c2b-5270-b8b5-d88278192ac2
-- title:
--   Vanish2: tr flag
-- statement:
--   The Vanish2 construction uses the tr flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NilradicalLatticeZMemSpan.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NilradicalLatticeZMemSpan.lean#L38-L45

import Mathlib
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E R : Type*} [Field E] [CommRing R] {n r : ℕ}

theorem Formalism.L2.SG.Pf.Vanish2.tr_flag (j : E →+* R) (ι : (Fin n → E) →+ (Fin n → R)) (hs : ∀ (c : E) x, ι (c • x) = j c • ι x)
    (M : Matrix (Fin n) (Fin n) E) (G : Matrix (Fin n) (Fin n) R) (hG : ∀ x, G *ᵥ ι x = ι (M *ᵥ x))
    (e : Fin r → Fin n → E) (S : Set (Fin r)) (x : Fin n → E)
    (hx : (M - 1) *ᵥ x ∈ Submodule.span E (e '' S)) :
    (G - 1) *ᵥ ι x ∈ Submodule.span R ((fun b => ι (e b)) '' S) := by sorry
