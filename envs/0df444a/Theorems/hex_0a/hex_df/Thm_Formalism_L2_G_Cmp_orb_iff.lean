-- Prove2me | Theorems.hex_0a.hex_df.Thm_Formalism_L2_G_Cmp_orb_iff
-- name    : Formalism.L2.G.Cmp.orb_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:24:59.637189+00:00
-- url     : https://prove2.me/theorems/0adf6ab8-2aa1-5622-bb77-afcb1f6de478
-- title:
--   Cmp: orb iff
-- statement:
--   The Cmp construction uses the orb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsMain.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ClsMain.lean#L50-L67

import Definitions.hex_e9.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsOrb
import Definitions.hex_fc.hex_8a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι' : Type} [Fintype ι'] {hc : ι' → HCParam R} {C : ColumnChain R ι' hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V}
    {L : ColLevel R F E sp gp C A clsLat} {p nV n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} {m : ℕ}

theorem Formalism.L2.G.Cmp.orb_iff (I : LocId L p nV W Qq) (hk : m + 1 = R.k) (y : GA sp) (g g' : Fin nV → GL (Fin (m + 1)) Qq) :
    (∃ γ ∈ HA sp, y⁻¹ * γ * y ∈ KA' L p ∧ g'⁻¹ * (prP I hk γ * g) ∈ stabTup (nV := nV) (k := m + 1) (Qq := Qq) W) ↔
      ∃ γ : gamC sp.cm.sig sp.gram0 (Formalism.L2.Herm.awayFrom₂ L p) (y : GL (Fin R.k) _),
        tupOf W g' = fun v => gMap W (prP I hk (ratA sp γ.1) v) (tupOf W g v) := by sorry
