-- Prove2me | Theorems.hex_0b.hex_8c.Thm_GlobalTheory_ThK_Dbl_Vf2_fr_iff
-- name    : GlobalTheory.ThK.Dbl.Vf2.fr_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T23:08:25.118222+00:00
-- url     : https://prove2.me/theorems/0b8cb2f9-57cb-5481-85b5-f8dc4e168304
-- title:
--   Vf2: fr iff
-- statement:
--   The Vf2 construction uses the fr iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompCA.lean#L64-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/CompCA.lean#L64-L93

import Definitions.hex_ae.hex_90.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SkewTwo
import Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
import Definitions.hex_23.hex_5f.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_MemIntLocOfIdem
import Definitions.hex_6a.hex_09.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CompCA
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Vf2
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open PositivityTheory.ThK PositivityTheory.ThK.Vac PositivityTheory.ThKH.Iwas GlobalTheory.Doubling PositivityTheory.ThKG.Loc.Cone.Vf
open Formalism.UG (bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}

theorem GlobalTheory.ThK.Dbl.Vf2.fr_iff {X : Spc F E n} {a : GL (Fin n) (Fv F v ⊗[F] E)}
    (ha : ∀ y : Fin n → Fv F v ⊗[F] E, (∀ i, y i ∈ intLoc F E v) ↔ a.1 *ᵥ y ∈ latLoc F X.L v) (M) :
    M ∈ Pres v X ↔ ∃ N : Matrix (Fin n) (Fin n) (intLoc F E v), (intLoc F E v).subtype.mapMatrix N = fr v a M := by sorry
