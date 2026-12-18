-- Prove2me | Theorems.hex_19.hex_7f.Thm_GlobalTheory_CkSMulRoot_isRootOfP_appTop
-- name    : GlobalTheory.CkSMulRoot.isRootOfP_appTop
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T02:03:06.62748+00:00
-- url     : https://prove2.me/theorems/197f6e11-1682-5501-8814-bf04056e4e27
-- title:
--   Ck SMul Root: is Root Of P app Top
-- statement:
--   The Ck SMul Root construction uses the is Root Of P app Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkRootMultiplicationScaling.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkRootMultiplicationScaling.lean#L34-L40

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkUniqueCharacterizationStatement
import Definitions.hex_41.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDividedDifference
import Definitions.hex_13.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassRootStatement
import Definitions.hex_0a.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoFlagLiftExistsStatement
import Definitions.hex_97.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkRootMultiplicationScaling
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CkSMulRoot

theorem GlobalTheory.CkSMulRoot.isRootOfP_appTop {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {p : ℕ}
    [Fact p.Prime] {Z Z₁ : GlobalTheory.Vert.Model O} (f : Z₁.X ⟶ Z.X) {g : Γ(Z.X, ⊤)} {a : ℕ}
    (hg : IsRootOfP p g a) : IsRootOfP p (f.appTop g) a := by sorry
