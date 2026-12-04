-- Prove2me | Theorems.hex_32.hex_4d.Thm_GlobalTheory_CompanionTheory_LinearChangeSchwartzBruhat_infPartPi_mulVec
-- name    : GlobalTheory.CompanionTheory.LinearChangeSchwartzBruhat.infPartPi_mulVec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:57:37.642483+00:00
-- url     : https://prove2.me/theorems/324d0259-21d7-51d1-b24d-603b1a8894b8
-- title:
--   Linear Change Schwartz Bruhat: inf Part Pi mul Vec
-- statement:
--   The Linear Change Schwartz Bruhat construction uses the inf Part Pi mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearChangeMemSchwartzBruhatPi.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LinearChangeMemSchwartzBruhatPi.lean#L48-L51

import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_9d.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open scoped SchwartzMap Classical
set_option synthInstance.maxSize 1000
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinearChangeSchwartzBruhat
open GroundTheory.Automorphic.Adele2 NumberField.mixedEmbedding
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.LinearChangeSchwartzBruhat.infPartPi_mulVec (A : Matrix ι ι 𝔸[k]) (x : ι → 𝔸[k]) :
    infPartPi (A *ᵥ x) = A.map infRingHom *ᵥ infPartPi x := by sorry
