-- Prove2me | Theorems.hex_31.hex_75.Thm_Formalism_L2_SG_Pf_Level_transfer3
-- name    : Formalism.L2.SG.Pf.Level.transfer3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:40:24.701279+00:00
-- url     : https://prove2.me/theorems/31750261-ef67-545a-bdd3-37f20997daa3
-- title:
--   Level: transfer3
-- statement:
--   The Level construction uses the transfer3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HermitianETransportInvariant.lean#L1498-L1547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/HermitianETransportInvariant.lean#L1498-L1547

import Mathlib
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_59.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelCore
import Definitions.hex_fc.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_PsiTrCore
import Definitions.hex_d7.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_DdTraceCore
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Level
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word}

theorem Formalism.L2.SG.Pf.Level.transfer3 {R : Type} [CommRing R] (ψ : X.B.I.E →+* R) (ι : (Fin X.B.I.n → X.B.I.E) →+ (Fin X.B.I.n → R))
    (hιs : ∀ (c : X.B.I.E) x, ι (c • x) = ψ c • ι x)
    (hR : (Fin X.B.I.n → R) → (Fin X.B.I.n → R) → R)
    (hRadd : ∀ x y y', hR (ι x) (y + y') = hR (ι x) y + hR (ι x) y')
    (hRsmul : ∀ x (c : R) y, hR (ι x) (c • y) = c * hR (ι x) y)
    (hh : ∀ x y, hR (ι x) (ι y) = ψ (hE X x y))
    (hsp : ∀ y, y ∈ Submodule.span R (Set.range ι))
    {N : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E} (hN : NRat (X := X) (u := u) N)
    (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) R) (hM : ∀ x, M *ᵥ ι x = ι (N *ᵥ x)) :
    ∀ y, (∀ a, hR (ι (X.eR a)) y = 0) → (M - 1) *ᵥ y ∈ Submodule.span R (Set.range fun a => ι (X.eR a)) := by sorry
