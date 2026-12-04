-- Prove2me | Theorems.hex_46.hex_af.Thm_GlobalTheory_FinAdIdent_loc_gen
-- name    : GlobalTheory.FinAdIdent.loc_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:05:51.370569+00:00
-- url     : https://prove2.me/theorems/46afccc8-5bae-5fcf-8073-5b2f48ad94f7
-- title:
--   Fin Ad Ident: loc gen
-- statement:
--   The Fin Ad Ident construction uses the loc gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryPart.lean#L488-L516
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnitaryPart.lean#L488-L516

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_a4.hex_79.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_IsometryCarriesCharacter
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_dc.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SquarePairGluing_ExistsDenLe
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV GlobalTheory.IndefiniteRowSideFullHecke.IsometryCarriesCharacter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinAdIdent
variable {D : D7}

theorem GlobalTheory.FinAdIdent.loc_gen {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {m n : ℕ} (σ : E →ₐ[F] E)
    (v : HeightOneSpectrum (𝓞 F)) (Λ : Submodule (𝓞 E) (Fin n → E)) (Λ' : Submodule (𝓞 E) (Fin m → E))
    (G : Matrix (Fin n) (Fin n) E) (G' : Matrix (Fin m) (Fin m) E) (j : Matrix (Fin m) (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))
    (hb : Function.Bijective j.mulVec)
    (hi : Formalism.UG.cT (Formalism.UG.sigR σ (Formalism.L2.Herm.Af F)) j * G'.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)) * j =
      G.map (Formalism.UG.inclE (F := F) (Formalism.L2.Herm.Af F)))
    (hl : j.mulVec '' (Formalism.L2.Herm.hatL (F := F) Λ : Set _) = (Formalism.L2.Herm.hatL (F := F) Λ' : Set _)) :
    (Function.Bijective (j.map (Formalism.UG.prV (E := E) v)).mulVec ∧
      Formalism.UG.cT (Formalism.UG.sigR σ (v.adicCompletion F)) (j.map (Formalism.UG.prV (E := E) v)) *
        G'.map (Formalism.UG.inclE (F := F) (v.adicCompletion F)) * j.map (Formalism.UG.prV (E := E) v) =
      G.map (Formalism.UG.inclE (F := F) (v.adicCompletion F))) ∧
    (j.map (Formalism.UG.prV (E := E) v)).mulVec '' (Formalism.L2.Herm.locL v Λ : Set _) = (Formalism.L2.Herm.locL v Λ' : Set _) := by sorry
