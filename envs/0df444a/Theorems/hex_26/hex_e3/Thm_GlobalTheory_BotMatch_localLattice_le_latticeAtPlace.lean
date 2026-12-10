-- Prove2me | Theorems.hex_26.hex_e3.Thm_GlobalTheory_BotMatch_localLattice_le_latticeAtPlace
-- name    : GlobalTheory.BotMatch.localLattice_le_latticeAtPlace
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T21:03:15.58493+00:00
-- url     : https://prove2.me/theorems/26e31824-5463-5265-b520-90d868541881
-- title:
--   Bot Match: local Lattice le lattice At Place
-- statement:
--   The Bot Match construction uses the local Lattice le lattice At Place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotPair.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotPair.lean#L32-L50

import Mathlib
import Definitions.hex_4b.hex_a7.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPure
import Definitions.hex_a8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponent
import Definitions.hex_a6.hex_10.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotPair
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.Grid (sgn)
noncomputable section
open GlobalTheory GlobalTheory.BotMatch
open GlobalTheory.LatVac (liftV)
open GlobalTheory.RealDict.FockMap
variable {D : D7}

theorem GlobalTheory.BotMatch.localLattice_le_latticeAtPlace {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
    {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} {Xs : Spc D.host.F D.host.E S.rank} {Ws : Spc D.host.F D.host.E T.rank}
    (hLS : ∀ s ∈ ΛS, star s ∈ Xs.L) (hLT : ∀ y ∈ GlobalTheory.SkewLat.scLat D.host.AA ΛT, y ∈ Ws.L) (v : Pl D.host.F) :
    ∀ u ∈ lattice₂ (mapO S T) (latA ΛS ΛT) v, u ∈ latAtV Xs Ws v := by sorry
