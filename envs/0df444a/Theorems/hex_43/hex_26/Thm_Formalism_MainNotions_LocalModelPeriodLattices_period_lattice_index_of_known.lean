-- Prove2me | Theorems.hex_43.hex_26.Thm_Formalism_MainNotions_LocalModelPeriodLattices_period_lattice_index_of_known
-- name    : Formalism.MainNotions.LocalModelPeriodLattices.period_lattice_index_of_known
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:26:55.477134+00:00
-- url     : https://prove2.me/theorems/4326af89-b6a8-5a88-ba7a-c72cb7a4bd7b
-- title:
--   Local Model Period Lattices: period lattice index of known
-- statement:
--   The Local Model Period Lattices construction uses the period lattice index of known property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L91-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/LocalModelPeriodLattices.lean#L91-L147

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_32.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualIdealInclusion
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_2a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferProductMonic
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_ca.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelProperties
import Definitions.hex_3d.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondVanishingOffRing
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalModelPeriodLattices
open NumberField NumberField.IsCMField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum
open scoped BigOperators nonZeroDivisors
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.MainNotions.LocalModelPeriodLattices.period_lattice_index_of_known (δ : ∀ p, (D.s.atP p).Fp)
    (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (i : ℕ) (hi : i ≤ D.R.rS + 1)
    (hPl : PlacesTau D)
    (h2 : ∀ t ∈ gdd (D := D) 2 (nu D.R.rS i i), t ∈ La M δ (nu D.R.rS i i) 1)
    (hidx : (AddSubgroup.closure (dualPsiG (D := D) (La M δ (nu D.R.rS i i) 1))).relIndex
      (gdd (D := D) (-1) (-((2 * D.R.rS + 3 - 2 * i : ℕ) : ℤ)) :
        Submodule (𝓞 D.host.E) D.host.E).toAddSubgroup = (Lat.gS D) ^ D.R.f) :
    G4 δ M i := by sorry
