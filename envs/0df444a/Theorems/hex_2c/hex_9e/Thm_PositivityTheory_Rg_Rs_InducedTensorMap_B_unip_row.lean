-- Prove2me | Theorems.hex_2c.hex_9e.Thm_PositivityTheory_Rg_Rs_InducedTensorMap_B_unip_row
-- name    : PositivityTheory.Rg.Rs.InducedTensorMap.B.unip_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:39.714943+00:00
-- url     : https://prove2.me/theorems/2c9eb6be-6dfb-570f-99dc-7409b9a16a0d
-- title:
--   B: unip row
-- statement:
--   The B construction uses the unip row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapB.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ResidualSpectrum/SliceTensors/PIndMapB.lean#L46-L51

import Definitions.hex_09.hex_0f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapA
import Definitions.hex_e7.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermLeviParabolicFormula
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_7f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipLevIntegral
import Definitions.hex_51.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenericFiniteByInduction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_06.hex_aa.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PIndMapB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
open PositivityTheory.Rg.Rs.InducedTensorMap.B
variable {R : Type} [CommRing R]

theorem PositivityTheory.Rg.Rs.InducedTensorMap.B.unip_row (x : BlockIx (r + s) r → R) (k : Fin s) (j : Fin (r + s)) :
    ((unip x : GL (Fin (r + s)) R) : Matrix _ _ R) (Fin.natAdd r k) j =
      (1 : Matrix (Fin (r + s)) (Fin (r + s)) R) (Fin.natAdd r k) j := by sorry
