-- Prove2me | Theorems.hex_1d.hex_71.Thm_GlobalTheory_RigidGeneric_pulls_of_secScal
-- name    : GlobalTheory.RigidGeneric.pulls_of_secScal
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:21:47.958136+00:00
-- url     : https://prove2.me/theorems/1d710e57-37bf-5fcd-9f8f-620a890decd7
-- title:
--   Rigid Generic: pulls of sec Scal
-- statement:
--   The Rigid Generic construction uses the pulls of sec Scal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L250-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L250-L270

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR
variable {W X X' X'' Z : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {k n m : ℕ}
  {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.RigidGeneric.pulls_of_secScal (hL : L.IsLB) {p : X'' ⟶ X} {g : X'' ⟶ X'} {g' : X' ⟶ X''} (e : g' ≫ g = 𝟙 _)
    {w : LB.Iso (L.pull p) (L'.pull g)} {v : LB.Iso L' (L.pull (g' ≫ p))}
    (hv : ∀ (Z : Scheme.{0}) (r : Z ⟶ X') (z : Z) (j : L.ι) (i : L'.ι), p (g' (r z)) ∈ L.U j → r z ∈ L'.U i →
      Geo.Tor.gw v r z j i = (Geo.Tor.gw w (r ≫ g') z i (fun _ => j))⁻¹)
    {a b : H0 L' k} {s : H0 (L.pull p) k} {t : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => (k : ℤ)))}
    {σ : H0 L k} (hs : Pulls w a s)
    (ht : ∀ (Z : Scheme.{0}) (r : Z ⟶ X'') (z : Z) (j : L.ι), p (r z) ∈ L.U j →
      gs r z (LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)) (t.f fun _ => j) = sw r z s (fun _ => j))
    {q : X'' ⟶ Sp R} {q' : X' ⟶ Sp S} {φ : R →+* S} (hq : g' ≫ q = q' ≫ spMap φ) {c : R}
    (h : GeneratorPullback.SecScal L (fun _ : Fin 1 => p) (fun _ => (k : ℤ)) t (fun _ : Fin 1 => 𝟙 X) (fun _ => (k : ℤ)) σ p (scal q c))
    (hb : fn b = consts L' q' (φ c) * fn a) : Pulls v σ b := by sorry
