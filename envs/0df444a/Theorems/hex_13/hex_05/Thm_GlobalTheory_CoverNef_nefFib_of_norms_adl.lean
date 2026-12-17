-- Prove2me | Theorems.hex_13.hex_05.Thm_GlobalTheory_CoverNef_nefFib_of_norms_adl
-- name    : GlobalTheory.CoverNef.nefFib_of_norms_adl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:57:09.06812+00:00
-- url     : https://prove2.me/theorems/13052c35-4016-5023-a389-fbd5fb3a5537
-- title:
--   Cover Nef: nef Fib of norms adl
-- statement:
--   The Cover Nef construction uses the nef Fib of norms adl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefFibreOfNormsPower.lean#L85-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NefFibreOfNormsPower.lean#L85-L99

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModel
import Definitions.hex_01.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsPullbackAlongCoverStatement
import Definitions.hex_d5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverRefinementGenericDegreeStatement
import Definitions.hex_ae.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsTensorPowerStatement
import Definitions.hex_58.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricOfSameNormsStatement
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPowIffStatement
import Definitions.hex_07.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibPullbackStatement
import Definitions.hex_24.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfSurjectivePullbackStatement
import Definitions.hex_54.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NefFibOfInducedOfInduced
import Definitions.hex_e4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsElementHeightDifference
import Definitions.hex_3a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverNormsPullbackPowerStatement
import Definitions.hex_a3.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormShiftRationalMultipleLogStatement
import Definitions.hex_3f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsScaleByConstantStatement
import Definitions.hex_00.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefFibreOfNormsPower
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverNef
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.CoverNef.nefFib_of_norms_adl : Hypotheses2 → ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (A : Adl (cxSt F) Y), A.NefFib →
    ∀ (V : Cover Y) (L : HermLB V.p) (k : ℕ), 0 < k → Norms V L (fun x => genAt A.D x ^ k) (fun σ y => k * lnAdl A σ y)
      (fun v e y => k * A.lg v e y) → NefFib L := by sorry
