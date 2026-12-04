-- Prove2me | solution 1 for GlobalTheory.SelmerLevel.sLen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:32:46.243215+00:00
-- url     : https://prove2.me/submissions/8cdc62a7-9ade-49e3-8e40-b88a21fb7074

import Mathlib
import Definitions.hex_31.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_BlochKatoPhases
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_72.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompatibleCoboundaries
import Theorems.hex_dc.hex_eb.Thm_GlobalTheory_SelmerLevel_lenN_selG
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerLevel
open Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.GaloisCohomology
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
namespace GlobalTheory.SelmerLevel
theorem _root_.solution (k : ℕ) (Q : Finset (HeightOneSpectrum (𝓞 D.host.E))) :
    sLen bkP i s k Q 1 = lenN (X.O i) (X.l i) (selG bkP i s (algebraMap (X.O0 i) (X.O i)) Q) := by
  haveI := X.Ok_fin i k
  haveI : FaithfulSMul (X.O i) (X.Ok i k) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (X.Ok_inj i k)
  exact lenN_selG bkP i s (O' := X.Ok i k) (algebraMap (X.O0 i) (X.O i)) (X.O_inj i) Q (X.l i)
end GlobalTheory.SelmerLevel
