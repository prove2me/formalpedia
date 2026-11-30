-- Prove2me | Theorems.hex_2f.hex_e4.Thm_PeterfalviProblem_layerFieldHom_two_factor
-- name    : PeterfalviProblem.layerFieldHom_two_factor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:23.674746+00:00
-- url     : https://prove2.me/theorems/2fe4bf8e-8a4e-4a63-b1ef-90f2cfe388fe
-- title:
--   Peterfalvi Problem: layer Field Hom two factor
-- statement:
--   Let `p₀ = p₁ + 1` with `p₀` and `p₁` norm-one, and let `z` be norm-one. Then
--
--   `d(z) = a(-p₀ᵉ zᵉ) · b(K z^{e²}) · a(p₁ᵉ zᵉ)`, where `K = p₁^{e²} - p₀^{e²}`.
--
--   Write `z = p₀ z - p₁ z` and apply `layerFieldHom_two_eq` to `p₀ z` and to `p₁ z`. The two factors
--   in the layer `b` merge, because each layer is a homomorphism from an abelian group.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L231-L261
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FieldLayers.lean#L231-L261

import Definitions.hex_8c.hex_97.Def_PeterfalviProblem_Proof_CubeRelation
import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
open PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem PeterfalviProblem.layerFieldHom_two_factor (data : Witness p q G) (hp : p = 3) {e : ℕ}
    (hexp : ∀ w ∈ data.U, conjGen data * w = w ^ e * conjGen data)
    (p₀ p₁ z : normOneUnits p q) (hpp : normOneVal p₀ = normOneVal p₁ + 1) :
    layerFieldHom data 2 (Multiplicative.ofAdd (normOneVal z))
      = (layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (p₀ ^ e * z ^ e))))⁻¹ *
        layerFieldHom data 1 (Multiplicative.ofAdd
          ((normOneVal (p₁ ^ (e * e)) - normOneVal (p₀ ^ (e * e))) * normOneVal (z ^ (e * e)))) *
        layerFieldHom data 0 (Multiplicative.ofAdd (normOneVal (p₁ ^ e * z ^ e))) := by sorry
