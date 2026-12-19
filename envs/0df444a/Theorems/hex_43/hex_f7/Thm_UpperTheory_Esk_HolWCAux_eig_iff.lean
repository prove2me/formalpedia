-- Prove2me | Theorems.hex_43.hex_f7.Thm_UpperTheory_Esk_HolWCAux_eig_iff
-- name    : UpperTheory.Esk.HolWCAux.eig_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T19:25:11.25319+00:00
-- url     : https://prove2.me/theorems/43f7e3cf-bcda-5a9a-84cb-7099249b8323
-- title:
--   Hol WCAux: eig iff
-- statement:
--   The Hol WCAux construction uses the eig iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfHolWC.lean#L87-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfHolWC.lean#L87-L106

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_57.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkComm
import Definitions.hex_29.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_HkReps
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ShortLatticeUnitarize_CompactBoxLattices_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ed.hex_ae.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_UopSum
import Definitions.hex_df.hex_56.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfHolWC
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_28.hex_bb.Thm_GlobalTheory_ArcQ_NormalForm_ExFr_eig_iff
import Theorems.hex_08.hex_2f.Thm_GlobalTheory_ConstBasis_eig_iff
import Theorems.hex_df.hex_c6.Thm_GlobalTheory_EigFlat_eig_iff
import Theorems.hex_25.hex_ba.Thm_GlobalTheory_FrameLift_eig_iff
import Theorems.hex_77.hex_1d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_eig_iff
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HolWCAux
open UpperTheory.Esk
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.HolWCAux.eig_iff [IsTotallyReal F] (hRel : HRel) {k : InfinitePlace F → ℕ} {c : Pl F → ℕ} {w : Pl F} {n : ℕ}
    {a : Fin n → GF F} (ha : IsReps c [w] a) {f : X (InfinitePlace F) × GF F → ℂ} {φ : TR.Sm F 2} (hrel : Rel k f φ.1)
    (hφ : φ ∈ Hi.fixd (TR.finRep F 2) (Kc c)) (α β : ℂ) :
    α • Dat.Op a f = β • f ↔ α • Uop w (locSm F w) (c w) φ = β • φ := by sorry
