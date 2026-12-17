-- Prove2me | Theorems.hex_3b.hex_6b.Thm_UpperTheory_Lit_Bur_sepLine_gap
-- name    : UpperTheory.Lit.Bur.sepLine_gap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:53.091881+00:00
-- url     : https://prove2.me/theorems/3b6b50a5-9bd2-5b76-aa60-a059e4aefbd8
-- title:
--   Bur: sep Line gap
-- statement:
--   The Bur construction uses the sep Line gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean#L63-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SepGap.lean#L63-L92

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_7d.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_GapArith
import Definitions.hex_3d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeparationLineOfBessel
import Definitions.hex_41.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsBesselFrameOfBesselDatumRealPlaceStatement
import Definitions.hex_39.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardCharTraceSingleRealPlaceStatement
import Definitions.hex_92.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselCharacterRealPlaceUnipotentEqTraceStatement
import Definitions.hex_28.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopLineFromSeparation
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FactorisationFromTopLine
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_38.hex_16.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SepGap
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur

theorem UpperTheory.Lit.Bur.sepLine_gap (hB : BurGapPos) (D : D7) (V A : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (r : ℕ)
    (F : D.what₂.Tau → Matrix (Fin V.rank) (Fin A.rank) ℂ) (e : D.what₂.Tau → Matrix (Fin V.rank) (Fin r) ℂ)
    (z : D.what₂.Tau → Fin V.rank → ℂ) (χ : D.what₂.Tau → Matrix (Fin V.rank) (Fin V.rank) ℂ → ℂ) (Wt : D.what₂.Tau → Type)
    [∀ τ, AddCommGroup (Wt τ)] [∀ τ, Module ℂ (Wt τ)] [∀ τ, FiniteDimensional ℂ (Wt τ)]
    (π : ∀ τ, Matrix (Fin A.rank) (Fin A.rank) ℂ → Module.End ℂ (Wt τ))
    (h : ∀ τ, GlobalTheory.RealBessel.IsFrame (gramAt D V τ) (gramAt D A τ) (F τ) (e τ) (z τ) ∧
      GlobalTheory.RealBessel.IsGeneric (gramAt D V τ) (e τ) (z τ) (χ τ) ∧
      GlobalTheory.RealBessel.IsContIrred (Formalism.QuantumDeterminants.UH (gramAt D A τ)) (π τ))
    (hc : ∀ τ, IsPosCfg (gramAt D V τ) (gramAt D A τ) (z τ)) (hg : HasGap M) :
    ∃ ℓ : (∀ τ, Wt τ) → M.Vec → ℂ, ∀ β, SepBes M F e χ π β → ∃ l : ℂ, ∀ x v, β x v = ℓ x v * l := by sorry
