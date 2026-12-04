-- Prove2me | Theorems.hex_09.hex_fb.Thm_GlobalTheory_CompanionTheory_GreenbergWiles_Assembly_card_pi_submodule
-- name    : GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.card_pi_submodule
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:44:51.032978+00:00
-- url     : https://prove2.me/theorems/09fbe7e7-4b86-5f5e-a34b-8c20d37e7e25
-- title:
--   Assembly: card pi submodule
-- statement:
--   The Assembly construction uses the card pi submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GreenbergWilesOfPoitouTate.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GreenbergWilesOfPoitouTate.lean#L35-L43

import Mathlib
import Definitions.hex_d5.hex_43.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PairSums_SumPair
import Definitions.hex_46.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SelmerGroupDualExactStatement
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDualAll
import Definitions.hex_c5.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesFormulaStatement
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalEulerPlaces
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalGlobalDual
import Definitions.hex_fc.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCohomologyLocalizationExactStatement
import Definitions.hex_68.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiPerpCondEqAnnihilatorSumPair
import Definitions.hex_18.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPrimitiveRootOfIsAlgClosure
import Definitions.hex_0b.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateShafarevichDualityH1Statement
import Definitions.hex_a4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateEulerCharacteristic
import Definitions.hex_01.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardComapMulCardKerMulCardEq
import Definitions.hex_69.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoitouTateNineTermExactStatement
import Definitions.hex_59.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumLocalDegreesOverLStatement
import Definitions.hex_67.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumPerfectApply
import Definitions.hex_72.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GreenbergWilesOfPoitouTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Representation Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.Published GlobalTheory.Published.PoitouTate PositivityTheory.S2pt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GreenbergWiles GlobalTheory.CompanionTheory.GreenbergWiles.Assembly

theorem GlobalTheory.CompanionTheory.GreenbergWiles.Assembly.card_pi_submodule {R ι : Type} [Semiring R] [Fintype ι] {X : ι → Type}
    [∀ i, AddCommMonoid (X i)] [∀ i, Module R (X i)] (L : ∀ i, Submodule R (X i)) :
    Nat.card (Submodule.pi Set.univ L) = ∏ i, Nat.card (L i) := by sorry
