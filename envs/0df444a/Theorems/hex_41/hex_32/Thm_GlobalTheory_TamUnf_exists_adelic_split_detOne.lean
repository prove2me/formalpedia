-- Prove2me | Theorems.hex_41.hex_32.Thm_GlobalTheory_TamUnf_exists_adelic_split_detOne
-- name    : GlobalTheory.TamUnf.exists_adelic_split_detOne
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:54:31.245622+00:00
-- url     : https://prove2.me/theorems/4132a926-9bf8-51b5-b56d-2e0859f8ab0c
-- title:
--   Tam Unf: exists adelic split det One
-- statement:
--   The Tam Unf construction uses the exists adelic split det One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicSplitting.lean#L28-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecialUnitaryAdelicSplitting.lean#L28-L69

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_dc.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicSplit
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_4f.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryAdelicSplitting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
open GlobalTheory GlobalTheory.TamUnf

theorem GlobalTheory.TamUnf.exists_adelic_split_detOne : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (M : ℕ)
    (J : Matrix (Fin M) (Fin M) E),
    ∃ e : SUAdelic σ J ≃ₜ*
        ((Matrix.GeneralLinearGroup.det.comp (HR (Ainf F) σ J).subtype).ker : Subgroup (HA (Ainf F) σ J)) ×
          finSU σ J,
      ∀ h, ((HA.mat (Ainf F) σ J (e h).1.1 : GL (Fin M) (Ainf F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Ainf F ⊗[F] E)) =
          ((HA.mat (AF F) σ J h.1 : GL (Fin M) (AF F ⊗[F] E)) : Matrix (Fin M) (Fin M) (AF F ⊗[F] E)).map
            (Algebra.TensorProduct.map (fstA F) (AlgHom.id F E)) ∧
        ((HA.mat (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) σ J (e h).2.1 : GL (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)) : Matrix (Fin M) (Fin M) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F ⊗[F] E)) =
          finMat σ J h.1 := by sorry
