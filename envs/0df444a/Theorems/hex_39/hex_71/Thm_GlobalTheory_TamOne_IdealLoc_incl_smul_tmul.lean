-- Prove2me | Theorems.hex_39.hex_71.Thm_GlobalTheory_TamOne_IdealLoc_incl_smul_tmul
-- name    : GlobalTheory.TamOne.IdealLoc.incl_smul_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:00:41.206161+00:00
-- url     : https://prove2.me/theorems/397106da-3a3e-5fd4-a703-b254fde15f3d
-- title:
--   Ideal Loc: incl smul tmul
-- statement:
--   The Ideal Loc construction uses the incl smul tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalLatticeIdealSmulMemIff.lean#L19-L23

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_2a.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIdealSmulMemIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory GlobalTheory.TamOne GlobalTheory.TamOne.IdealLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.TamOne.IdealLoc.incl_smul_tmul {v : HeightOneSpectrum (𝓞 F)} (s : 𝓞 E) (a : Fv F v) (x : Fin n → E) :
    intLocIncl (E := E) v s • (fun i => a ⊗ₜ[F] x i) = fun i => a ⊗ₜ[F] (s • x) i := by sorry
