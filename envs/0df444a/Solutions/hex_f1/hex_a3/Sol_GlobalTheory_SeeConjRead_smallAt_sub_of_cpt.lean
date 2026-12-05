-- Prove2me | solution 1 for GlobalTheory.SeeConjRead.smallAt_sub_of_cpt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:02:39.716783+00:00
-- url     : https://prove2.me/submissions/5ed47bdd-d39f-4c1f-80a9-b0c8158bd01d

import Mathlib
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_6b.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairTable
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_4f.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagPairingTableIdempotentComponentOne
import Theorems.hex_1f.hex_42.Thm_GlobalTheory_SeeConjRead_smallAt_natCast_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.SeeConjRead
theorem solution {D : D7} {PP : Pl D.host.E} {N : ℕ} (hN : (N : 𝓞 D.host.E) ∈ PP.asIdeal)
    {ι : Type} [DecidableEq ι] {i j : ι} {c e : EAf D} (he : GlobalTheory.StdFrames.cpt PP e = 1)
    (h : ∃ t ∈ GlobalTheory.StdFrames.OA D, c - (if i = j then e else 0) = (N : EAf D) * t) :
    SmallAt PP (c - if i = j then 1 else 0) := by
  obtain ⟨t, ht, e'⟩ := h
  have h1 : GlobalTheory.StdFrames.cpt PP (c - if i = j then 1 else 0) = GlobalTheory.StdFrames.cpt PP ((N : EAf D) * t) := by
    rw [← e']
    split_ifs <;> simp [he]
  have h2 := smallAt_natCast_mul hN ht
  unfold SmallAt at h2 ⊢
  rwa [h1]
